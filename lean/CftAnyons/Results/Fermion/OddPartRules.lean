/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The odd part of a Fock representation as a representation of the even algebra

Let `(c, Ω)` be a Fock representation of `h` on `F`, `j : H → F` an even part and `j₁ : K → F` an
isometry onto its orthogonal complement, the odd part. The field `c g` of a unit vector `g` is a
self-adjoint unitary that exchanges the two parts. So it carries the even algebra of a set `W` to
the odd part. If `g` is real orthogonal to `W`, this is the restriction of the products `c f * c f'`
to the odd part, for every choice of `g`.

## Main results

* `CftAnyons.IsFockRep.exists_eq_smul_add_smul_parity`: the operators that commute with all products
  of two fields are the combinations of `1` and the parity.
* `CftAnyons.IsEvenPart.exists_oddEquiv`: the unitary of the odd onto the even part that a unit
  vector gives.
* `CftAnyons.IsEvenPart.oddEquiv_symm_apply`: conjugation with this unitary.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

private theorem field_field_apply {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) (g : h) (x : F) :
    c g (c g x) = ((‖g‖ ^ 2 : ℝ) : ℂ) • x := DFunLike.congr_fun (hc.mul_self g) x

/-- An operator that commutes with all products of two fields is a combination of the identity and
the parity. `module: odd-part-rules.commutant` -/
theorem IsFockRep.exists_eq_smul_add_smul_parity {h F : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {S : F →L[ℂ] F}
    (hS : ∀ f g, Commute S (c f * c g)) : ∃ z w : ℂ, S = z • 1 + w • P := by
  obtain h0 | h0 := subsingleton_or_nontrivial h
  · obtain ⟨z, hz⟩ := hc.eq_smul_one (T := S) fun f ↦ by simp [Subsingleton.elim f 0]
    exact ⟨z, 0, by simp [hz]⟩
  have hPP : P * P = 1 := by
    obtain ⟨z, hz⟩ := hc.eq_smul_one (T := P * P) fun f ↦ by
      rw [commute_iff_eq, mul_assoc, hPc, mul_neg, ← mul_assoc, hPc, neg_mul, neg_neg, mul_assoc]
    have h1 : Ω = z • Ω := by simpa [hP] using DFunLike.congr_fun hz Ω
    have hΩ : Ω ≠ 0 := norm_ne_zero_iff.mp (by simp [hc.norm_vacuum])
    have : z = 1 := by
      refine (smul_left_injective ℂ hΩ (?_ : (1 : ℂ) • Ω = z • Ω)).symm
      rwa [one_smul]
    rw [hz, this, one_smul]
  obtain ⟨e, he⟩ : ∃ e : h, ‖e‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : h)
    exact ⟨_, norm_smul_inv_norm (𝕜 := ℂ) hx⟩
  have hee : c e * c e = 1 := by simp [hc.mul_self, he]
  -- conjugation with one field exchanges `S` and `Z` when a field moves past them
  set Z := c e * S * c e with hZ
  have h₁ (f : h) : c f * S = Z * c f := by
    rw [hZ, mul_assoc, mul_assoc, (hS e f).eq, ← mul_assoc, ← mul_assoc, hee, one_mul]
  have h₂ (f : h) : c f * Z = S * c f := by
    rw [hZ, ← mul_assoc, ← mul_assoc, ← (hS f e).eq, mul_assoc, mul_assoc, hee, mul_one]
  obtain ⟨a, ha⟩ := hc.eq_smul_one (T := S + Z) fun f ↦ by
    rw [commute_iff_eq, mul_add, add_mul, h₁, h₂, add_comm]
  obtain ⟨b, hb⟩ := hc.eq_smul_one (T := P * (S - Z)) fun f ↦ by
    rw [commute_iff_eq, ← mul_assoc, ← neg_eq_iff_eq_neg.mpr (hPc f), neg_mul, mul_assoc,
      mul_assoc, mul_sub, sub_mul, h₁, h₂, ← mul_neg, neg_sub]
  have hb' : S - Z = b • P := by
    rw [← one_mul (S - Z), ← hPP, mul_assoc, hb, mul_smul_comm, mul_one]
  refine ⟨a / 2, b / 2, ?_⟩
  calc S = (2⁻¹ : ℂ) • ((S + Z) + (S - Z)) := by module
    _ = _ := by rw [ha, hb']; module

/-- The field of a unit vector is a unitary of the odd part onto the even part.
`module: odd-part-rules.charge` -/
theorem IsEvenPart.exists_oddEquiv {h F H K : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) {g : h}
    (hg : ‖g‖ = 1) : ∃ V : K ≃ₗᵢ[ℂ] H, ∀ x, j (V x) = c g (j₁ x) := by
  have hgg (x : F) : c g (c g x) = x := by simp [field_field_apply hc, hg]
  have hV (x : K) : j (adjoint j.toContinuousLinearMap (c g (j₁ x))) = c g (j₁ x) := by
    obtain ⟨y, hy⟩ := (hj.apply_mem_range_of_orthogonal hc hj₁ g g x).2.1
    rw [← hy]
    exact congrArg j (DFunLike.congr_fun
      (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) y)
  let V : K →ₗᵢ[ℂ] H :=
    { toLinearMap :=
        (adjoint j.toContinuousLinearMap ∘L c g ∘L j₁.toContinuousLinearMap).toLinearMap
      norm_map' x := by
        rw [← j.norm_map]
        exact (congrArg norm (hV x)).trans (by
          rw [norm_field_apply hc.isSelfAdjoint hc.mul_self, hg, one_mul, j₁.norm_map]) }
  refine ⟨LinearIsometryEquiv.ofSurjective V fun y ↦ ?_, hV⟩
  obtain ⟨x, hx⟩ := (hj.apply_mem_range_of_orthogonal hc hj₁ g g 0).2.2 y
  exact ⟨x, j.injective ((hV x).trans (by rw [hx, hgg]))⟩

/-- Let `V` be the unitary of the odd onto the even part that a vector `g` gives, and let `g` be
real orthogonal to `W`. Conjugation with `V` maps the generators of the even algebra of `W` to the
restrictions of the products of two fields to the odd part, and on the even algebra of `W` it does
not depend on `g`. `module: odd-part-rules.transport` -/
theorem IsEvenPart.oddEquiv_symm_apply {h F H K : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F} {W : Set h} {g : h}
    (hg : ∀ f ∈ W, (inner ℂ f g).re = 0) {V : K ≃ₗᵢ[ℂ] H} (hV : ∀ x, j (V x) = c g (j₁ x)) :
    (∀ f ∈ W, ∀ f' ∈ W, ∀ x,
      j₁ (V.symm (adjoint j.toContinuousLinearMap (c f (c f' (j (V x)))))) = c f (c f' (j₁ x))) ∧
    ∀ g' : h, (∀ f ∈ W, (inner ℂ f g').re = 0) → ∀ V' : K ≃ₗᵢ[ℂ] H, (∀ x, j (V' x) = c g' (j₁ x)) →
      ∀ a ∈ evenAlgebra c j W, ∀ x, V.symm (a (V x)) = V'.symm (a (V' x)) := by
  have hinv := hj.apply_mem_range hc
  have hsymm (y : H) : j₁ (V.symm y) = c g (j y) := by
    obtain ⟨x, rfl⟩ := V.surjective y
    rw [V.symm_apply_apply, hV, field_field_apply hc]
    obtain rfl | hx := eq_or_ne x 0
    · simp
    have h : ‖x‖ = ‖g‖ * ‖x‖ := by
      rw [← j₁.norm_map, ← norm_field_apply hc.isSelfAdjoint hc.mul_self, ← hV, j.norm_map,
        V.norm_map, j₁.norm_map]
    have hg1 : ‖g‖ = 1 := (mul_eq_right₀ (norm_ne_zero_iff.mpr hx)).mp h.symm
    simp [hg1]
  have hanti {f : h} (hf : f ∈ W) (x : F) : c g (c f x) = -c f (c g x) := by
    have := hc.anticomm f g
    rw [hg f hf, mul_zero, Complex.ofReal_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_right (DFunLike.congr_fun this x)
  refine ⟨fun f hf f' hf' x ↦ ?_, fun g' hg' V' hV' a ha x ↦ ?_⟩
  · rw [hsymm, apply_adjoint_generator hinv, hanti hf, hanti hf', map_neg, neg_neg, ← hsymm,
      V.symm_apply_apply]
  · -- `V' V⁻¹` is the generator of `g'` and `g`
    have hB (y : H) : adjoint j.toContinuousLinearMap (c g' (c g (j y))) = V' (V.symm y) :=
      j.injective (by rw [apply_adjoint_generator hinv, hV', hsymm])
    have hcomm := evenAlgebra_commute hc hinv (V := W) (W := {g', g}) (by
      rintro f hf _ (rfl | rfl)
      exacts [hg' f hf, hg f hf]) a ha _
      (generator_mem_evenAlgebra c j (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    have h : a (V' (V.symm (V x))) = V' (V.symm (a (V x))) := by
      rw [← hB, ← hB]
      exact DFunLike.congr_fun hcomm.eq (V x)
    rw [V.symm_apply_apply] at h
    rw [h, V'.symm_apply_apply]

end CftAnyons
