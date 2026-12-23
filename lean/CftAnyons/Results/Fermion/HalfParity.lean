/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.EvenExpectations

/-!
# The parity of one summand on the even part, and conjugation by two fields

Two facts about the even part `j : H → F` of a Fock representation `(c, Ω)` of `h`. The proof of the
finite index bound in `CftAnyons.Results.Fermion.EvenExpectations` provides both before compression.

## Main results

* `CftAnyons.IsFockRep.exists_halfParity`: the parity of one summand of `h ⊕ h`, as a self-adjoint
  unitary on `H`.
* `CftAnyons.IsFockRep.conj_mem_evenAlgebra_commutant`: conjugation by the product of two real
  orthogonal unit fields preserves the commutants of the even algebras.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- **The half parity.** A real-linear isometry `R` of `h` onto `h ⊕ h` with square summable defect
gives a self-adjoint unitary `v` on the even part that commutes with the products of two fields from
one summand and anticommutes with the products of two fields from different summands.
`module: half-parity.parity` -/
theorem IsFockRep.exists_halfParity (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    ∃ v : H →L[ℂ] H, star v = v ∧ v * v = 1 ∧
      (∀ f g, (R f).fst = 0 → (R g).fst = 0 → Commute v
        (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)) ∧
      (∀ f g, (R f).snd = 0 → (R g).snd = 0 → Commute v
        (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)) ∧
      ∀ f g, (R f).fst = 0 → (R g).snd = 0 →
        v * (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) =
          -((adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) * v) := by
  obtain ⟨v₀, hs, h₂, hfst, hsnd, hr⟩ := hc.exists_summandParity hj R e hR
  -- the compression `v` of `v₀` is its restriction, and so is that of a product of two fields
  obtain ⟨v, hv⟩ : ∃ v, v = adjoint j.toContinuousLinearMap ∘L v₀ ∘L j.toContinuousLinearMap :=
    ⟨_, rfl⟩
  have hjv (x : H) : j (v x) = v₀ (j x) := by
    obtain ⟨y, hy⟩ := hr x
    have : v x = y := by
      rw [hv]
      change adjoint j.toContinuousLinearMap (v₀ (j x)) = y
      rw [← hy]
      exact DFunLike.congr_fun
        (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) y
    rw [this, hy]
  have hjB (f g : h) (x : H) : j ((adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L
      j.toContinuousLinearMap) x) = (c f * c g) (j x) :=
    apply_adjoint_generator (hj.apply_mem_range hc) f g x
  have hcomm {f g : h} (h : v₀ * (c f * c g) = c f * c g * v₀) : Commute v
      (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun x ↦ j.injective <| by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hjv, hjB, hjB, hjv]
      exact DFunLike.congr_fun h (j x)
  refine ⟨v, ?_, ?_, fun f g hf hg ↦ hcomm ?_, fun f g hf hg ↦ hcomm ?_, fun f g hf hg ↦ ?_⟩
  · rw [hv, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint v₀, hs,
      comp_assoc]
  · refine ContinuousLinearMap.ext fun x ↦ j.injective ?_
    rw [mul_apply_eq_comp, hjv, hjv]
    exact DFunLike.congr_fun h₂ (j x)
  · rw [← mul_assoc, hfst f hf, neg_mul, mul_assoc, hfst g hg, mul_neg, neg_neg, mul_assoc]
  · rw [← mul_assoc, hsnd f hf, mul_assoc, hsnd g hg, mul_assoc]
  · have h : v₀ * (c f * c g) = -(c f * c g * v₀) := by
      rw [← mul_assoc, hfst f hf, neg_mul, mul_assoc, hsnd g hg, mul_assoc]
    refine ContinuousLinearMap.ext fun x ↦ j.injective ?_
    rw [neg_apply, map_neg, mul_apply_eq_comp, mul_apply_eq_comp, hjv, hjB, hjB, hjv]
    exact DFunLike.congr_fun h (j x)

/-- The product `w` of the fields of two unit vectors, one from each of two real orthogonal sets
`V`, `W`, is unitary on the even part, and conjugation by it maps the commutants of the even
algebras of `V` and of `W` into themselves. `module: half-parity.conjugation` -/
theorem IsFockRep.conj_mem_evenAlgebra_commutant (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {V W : Set h} (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) {f₀ g₀ : h} (hf₀ : f₀ ∈ V)
    (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {w : H →L[ℂ] H}
    (hw : w = adjoint j.toContinuousLinearMap ∘L (c f₀ * c g₀) ∘L j.toContinuousLinearMap) :
    w ∈ unitary (H →L[ℂ] H) ∧
      (∀ x ∈ (evenAlgebra c j V).commutant, w * x * star w ∈ (evenAlgebra c j V).commutant) ∧
      ∀ x ∈ (evenAlgebra c j W).commutant, w * x * star w ∈ (evenAlgebra c j W).commutant := by
  obtain ⟨hs, h₂, hmem⟩ := hc.mul_mul_mem_evenAlgebra_commutant hj hVW hf₀ hg₀ hf hg hw
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hs, neg_mul, h₂, neg_neg]
  · rw [hs, mul_neg, h₂, neg_neg]
  · rw [hs, mul_neg]
    exact neg_mem (hmem V (.inl rfl) x hx)
  · rw [hs, mul_neg]
    exact neg_mem (hmem W (.inr rfl) x hx)

end CftAnyons
