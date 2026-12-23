/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwoBranchSpace
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# The localised one-particle vectors of two branches

The one-particle vectors of two branches that are localised in a proper arc form a standard
subspace, and its real orthogonal complement is the space of the complementary arc.

Both statements come from the two copies of `ℓ²(ℕ)`. The conjugation of the first component is a
real-linear isometry, so it keeps the real part of the inner product. The space of an arc contains
no complex line, and the same holds for the complementary arc. By duality the space is cyclic.

The real inner product is the real part of the complex one, the scoped instance of
`ClosedSubmodule`.
-/

@[expose] public section

open ClosedSubmodule

namespace CftAnyons

/-- A closed real subspace is standard if neither it nor its real orthogonal complement contains a
complex line. -/
private theorem exists_standardSubspace_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {V W : ClosedSubmodule ℝ E} (hVW : Vᗮ = W)
    (hV : ∀ x ∈ V, -Complex.I • x ∈ V → x = 0) (hW : ∀ x ∈ W, -Complex.I • x ∈ W → x = 0) :
    ∃ K : StandardSubspace E, K.toClosedSubmodule = V := by
  have key {U : ClosedSubmodule ℝ E} (hU : ∀ x ∈ U, -Complex.I • x ∈ U → x = 0) :
      U ⊓ U.mulI = ⊥ := eq_bot_iff.mpr fun x hx ↦
    mem_bot.mpr (hU x (mem_inf.mp hx).1 (mem_mulI_iff'.mp (mem_inf.mp hx).2))
  refine ⟨⟨V, key hV, ?_⟩, rfl⟩
  rw [← orthogonal_orthogonal_eq (V ⊔ V.mulI), ← inf_orthogonal, ← mulI_orthogonal, hVW, key hW,
    bot_orthogonal_eq_top]

/-- The conjugation of `ℓ²(ℕ)` is symmetric for the real part of the inner product. -/
private theorem re_inner_star_left (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    (inner ℂ (star x) y).re = (inner ℂ x (star y)).re := by
  rw [← Complex.conj_re (inner ℂ x (star y)), lp.inner_eq_tsum, lp.inner_eq_tsum,
    Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp [lp.star_apply, mul_comm]

/-- The space of the one-particle vectors of two branches grows with the set of points of the
circle. `module: two-branch-space.mono` -/
theorem twoBranchSpace_mono {S T : Set (OnePoint ℝ)} (h : S ⊆ T) :
    twoBranchSpace S ≤ twoBranchSpace T := by
  have hST : majoranaSpace S ≤ majoranaSpace T :=
    majoranaSpace_mono (by rw [Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty)
  exact fun p hp ↦ ⟨hST hp.1, hST hp.2⟩

/-- **Duality for an arc**: the real orthogonal complement of the space of a proper arc is the space
of the complementary arc. `module: two-branch-space.arc_compl` -/
theorem twoBranchSpace_arc_orthogonal (I : ProperArc) :
    (twoBranchSpace (I : Set (OnePoint ℝ)))ᗮ = twoBranchSpace (I.compl : Set (OnePoint ℝ)) := by
  refine SetLike.ext fun p ↦ ?_
  have hI (x : lp (fun _ : ℕ ↦ ℂ) 2) : x ∈ majoranaSpace (I.compl : Set (OnePoint ℝ)) ↔
      ∀ y ∈ majoranaSpace (I : Set (OnePoint ℝ)), (inner ℂ y x).re = 0 := by
    rw [← majoranaSpace_arc_orthogonal]
    exact mem_orthogonal_iff_re
  refine mem_orthogonal_iff_re.trans (Iff.trans ?_ (and_congr (hI _) (hI _)).symm)
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun h q hq ↦ ?_⟩
  · have := h (WithLp.toLp 2 (star a, 0)) ⟨by simpa using ha, zero_mem _⟩
    simpa [WithLp.prod_inner_apply, re_inner_star_left] using this
  · have := h (WithLp.toLp 2 (0, b)) ⟨by simp, hb⟩
    simpa [WithLp.prod_inner_apply] using this
  · have h₁ := h.1 _ hq.1
    rw [re_inner_star_left, star_star] at h₁
    rw [WithLp.prod_inner_apply, Complex.add_re]
    exact (congrArg₂ (· + ·) h₁ (h.2 _ hq.2)).trans (add_zero 0)

/-- The space of a proper arc contains no complex line. -/
private theorem eq_zero_of_mem_twoBranchSpace (I : ProperArc) (p : TwoBranchL2)
    (hp : p ∈ twoBranchSpace (I : Set (OnePoint ℝ)))
    (hp' : -Complex.I • p ∈ twoBranchSpace (I : Set (OnePoint ℝ))) : p = 0 := by
  obtain ⟨K, hK⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  have key {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ)))
      (hx' : -Complex.I • x ∈ majoranaSpace (I : Set (OnePoint ℝ))) : x = 0 := by
    rw [← hK] at hx hx'
    exact mem_bot.mp (K.IsSeparating ▸ mem_inf.mpr ⟨hx, mem_mulI_iff'.mpr hx'⟩)
  have hI : -Complex.I • star p.fst = (-1 : ℝ) • star (-Complex.I • p).fst := by simp [star_smul]
  have h₁ : star p.fst = 0 := key hp.1 (hI ▸ (majoranaSpace _).smul_mem (-1 : ℝ) hp'.1)
  exact WithLp.ofLp_injective 2 (Prod.ext (star_eq_zero.mp h₁) (key hp.2 hp'.2))

/-- The space of a proper arc is a standard subspace. `module: two-branch-space.standard` -/
theorem exists_standardSubspace_twoBranchSpace (I : ProperArc) :
    ∃ K : StandardSubspace TwoBranchL2,
      K.toClosedSubmodule = twoBranchSpace (I : Set (OnePoint ℝ)) :=
  exists_standardSubspace_of_orthogonal (twoBranchSpace_arc_orthogonal I)
    (eq_zero_of_mem_twoBranchSpace I) (eq_zero_of_mem_twoBranchSpace I.compl)

end CftAnyons
