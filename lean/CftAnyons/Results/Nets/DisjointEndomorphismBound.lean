/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Results.Nets.IndexLowerBound
import CftAnyons.Results.Nets.IntertwinerSlices
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# Finite two-interval index bounds the number of disjoint transportable endomorphisms

Replace the members of the family by endomorphisms localised in the first arc. Their transporters to
the second arc are unitaries `w i` in the dual algebra of the two arcs. The value of the expectation
on `w i* w j` intertwines two disjoint endomorphisms, so it is zero, and orthogonal unitaries bound
the constant of the expectation.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons
namespace CircleNet

/-- Irreducible representations of the line restriction that are not unitarily equivalent are
disjoint. `module: disjoint-endomorphism-bound.of_irreducible` -/
theorem areDisjoint_of_irreducible {H K₁ K₂ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A : CircleNet H} {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)} {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)}
    (h₁ : A.IsLocallyNormalRep {J | J.IsBounded} π₁)
    (h₂ : A.IsLocallyNormalRep {J | J.IsBounded} π₂)
    (hirr₁ : ∀ T : K₁ →L[ℂ] K₁, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J,
      Commute T (π₁ a)) → ∃ z : ℂ, T = z • 1)
    (hirr₂ : ∀ T : K₂ →L[ℂ] K₂, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J,
      Commute T (π₂ a)) → ∃ z : ℂ, T = z • 1)
    (hne : ¬∃ V : K₁ ≃ₗᵢ[ℂ] K₂, ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ∀ ξ,
      V (π₁ a ξ) = π₂ a (V ξ)) : A.AreDisjoint π₁ π₂ := by
  intro T hT
  by_contra hT₀
  have hT' (J : ProperArc) (hJ : J.IsBounded) (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) :
      adjoint T ∘L π₂ a = π₁ a ∘L adjoint T := by
    have h := congrArg adjoint (hT J hJ _ (star_mem ha))
    rw [adjoint_comp, adjoint_comp, h₁.map_star J hJ a ha, h₂.map_star J hJ a ha,
      star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, adjoint_adjoint] at h
    exact h.symm
  obtain ⟨z, hz⟩ := hirr₁ (adjoint T ∘L T) fun J hJ a ha ↦ by
    change (adjoint T ∘L T) ∘L π₁ a = π₁ a ∘L (adjoint T ∘L T)
    rw [comp_assoc, hT J hJ a ha, ← comp_assoc, hT' J hJ a ha, comp_assoc]
  obtain ⟨w, hw⟩ := hirr₂ (T ∘L adjoint T) fun J hJ a ha ↦ by
    change (T ∘L adjoint T) ∘L π₂ a = π₂ a ∘L (T ∘L adjoint T)
    rw [comp_assoc, hT' J hJ a ha, ← comp_assoc, hT J hJ a ha, comp_assoc]
  obtain ⟨ξ, hξ⟩ := DFunLike.ne_iff.1 hT₀
  have hTT (η : K₁) : adjoint T (T η) = z • η := congr($hz η)
  have hw₀ : w ≠ 0 := by
    rintro rfl
    refine hξ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
    have h : T (adjoint T (T ξ)) = 0 := by simpa using congr($hw (T ξ))
    have h' : adjoint T (T ξ) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), adjoint_inner_left, h, inner_zero_right]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_left, h', inner_zero_left, map_zero]
  have hnorm (η : K₁) : ‖T η‖ ^ 2 = z.re * ‖η‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, hTT, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hpos : 0 < z.re := by
    have h₁ : 0 < ‖T ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
    rw [hnorm] at h₁
    exact pos_of_mul_pos_left h₁ (sq_nonneg _)
  have hr : 0 < √z.re := Real.sqrt_pos.2 hpos
  let V₀ : K₁ →ₗᵢ[ℂ] K₂ := ⟨(((√z.re)⁻¹ : ℂ) • T).toLinearMap, fun η ↦ by
    change ‖((√z.re)⁻¹ : ℂ) • T η‖ = ‖η‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_iff_eq_mul₀
      hr.ne', ← sq_eq_sq₀ (norm_nonneg _) (by positivity), hnorm, mul_pow, Real.sq_sqrt hpos.le]⟩
  have hV₀ (η : K₁) : V₀ η = ((√z.re)⁻¹ : ℂ) • T η := rfl
  have hsurj : Function.Surjective V₀ := fun η ↦ by
    refine ⟨((√z.re : ℂ) * w⁻¹) • adjoint T η, ?_⟩
    have h : T (adjoint T η) = w • η := congr($hw η)
    have : (√z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [hV₀, map_smul, h, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ this,
      one_mul, inv_mul_cancel₀ hw₀, one_smul]
  refine hne ⟨.ofSurjective V₀ hsurj, fun J hJ a ha η ↦ ?_⟩
  change V₀ _ = π₂ a (V₀ η)
  rw [hV₀, hV₀, map_smul]
  exact congr(_ • $(congr($(hT J hJ a ha) η)))

/-- A transportable map is unitarily equivalent to an endomorphism localised in `I₁`, and a unitary
of the dual algebra of `I₁` and `I₂` carries that one to the identity on the algebra of `I₁`. -/
private theorem IsTransportable.exists_localised {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hρ : A.IsTransportable ρ) {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (I₁ : Set (OnePoint ℝ)) I₂) :
    ∃ (σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (u w : H →L[ℂ] H), A.IsLocalisedIn σ I₁ ∧
      u ∈ unitary (H →L[ℂ] H) ∧
      (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, u * ρ a = σ a * u) ∧
      w ∈ A.twoArcDual I₁ I₂ ∧ w ∈ unitary (H →L[ℂ] H) ∧
      ∀ a ∈ A.algebras I₁, w * σ a = a * w := by
  obtain ⟨σ, u, hσ, hu, hi⟩ := hρ I₁ h₁
  obtain ⟨τ, v, hτ, hv, hi'⟩ := hρ I₂ h₂
  have key (J : ProperArc) (hJ : J.IsBounded) (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) :
      v * star u * σ a = τ a * (v * star u) := by
    have h : star u * σ a = ρ a * star u := by
      rw [← mul_one (star u * σ a), ← Unitary.mul_star_self_of_mem hu, ← mul_assoc,
        mul_assoc (star u), ← hi J hJ a ha, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
    rw [mul_assoc, h, ← mul_assoc, hi' J hJ a ha, mul_assoc]
  refine ⟨σ, u, v * star u, hσ, hu, hi, mem_twoArcDual_iff.2 fun K hK hK₁ hK₂ y hy ↦ ?_,
    mul_mem hv (Unitary.star_mem hu), fun a ha ↦ ?_⟩
  · have h := key K hK y hy
    rw [hσ.localised K hK hK₁ y hy, hτ.localised K hK hK₂ y hy] at h
    exact h.symm
  · rw [key I₁ h₁ a ha, hτ.localised I₁ h₁ h₁₂ a ha]

/-- **One pair of arcs bounds the number of disjoint transportable endomorphisms.** Let the net be
rotation covariant, Haag dual, strongly additive and split on a separable space. If for one pair of
bounded arcs with disjoint closures a normal conditional expectation `E` of the dual algebra onto
the algebra of the two arcs satisfies `c x ≤ E x` for `x ≥ 0`, with `c > 0`, then a family of
pairwise disjoint transportable endomorphisms is finite and has at most `1 / c` members. They may be
reducible, with infinite multiplicity. `module: disjoint-endomorphism-bound.main` -/
theorem finite_and_card_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*}
    {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) : Finite ι ∧ Nat.card ι * c ≤ 1 := by
  have : Nontrivial H := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using A.vacuum_norm⟩
  have hI := h₁₂.mono subset_closure subset_closure
  choose σ u w hσ hu hi hwM hw hwσ using fun i ↦ (hρ i).exists_localised h₁ h₂ hI
  -- it suffices to bound the finite subfamilies
  suffices key : ∀ S : Finset ι, S.card * c ≤ 1 by
    have hfin : Finite ι := by
      by_contra h
      rw [not_finite_iff_infinite] at h
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
      obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ι n
      exact ((div_lt_iff₀ hc).1 hn).not_ge (hS ▸ key S)
    have := Fintype.ofFinite ι
    exact ⟨hfin, by simpa [Nat.card_eq_fintype_card] using key Finset.univ⟩
  -- the localised endomorphisms are disjoint too
  have hdσ (i j : ι) (hij : i ≠ j) : A.AreDisjoint (σ i) (σ j) := by
    intro T hT
    have h := hd hij (star (u j) * T * u i) fun J hJ a ha ↦ by
      have h' : star (u j) * σ j a = ρ j a * star (u j) := by
        rw [← mul_one (star (u j) * σ j a), ← Unitary.mul_star_self_of_mem (hu j), ← mul_assoc,
          mul_assoc (star (u j)), ← hi j J hJ a ha, ← mul_assoc,
          Unitary.star_mul_self_of_mem (hu j), one_mul]
      have hT' : T * σ i a = σ j a * T := hT J hJ a ha
      change star (u j) * T * u i * ρ i a = ρ j a * (star (u j) * T * u i)
      rw [mul_assoc, hi i J hJ a ha, ← mul_assoc, mul_assoc (star (u j)), hT', ← mul_assoc, h']
      simp only [mul_assoc]
    calc T = u j * (star (u j) * T * u i) * star (u i) := by
          simp only [mul_assoc]
          rw [Unitary.mul_star_self_of_mem (hu i), mul_one, ← mul_assoc,
            Unitary.mul_star_self_of_mem (hu j), one_mul]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  intro S
  by_cases hA : ∃ I : ProperArc, ∀ a ∈ A.algebras I, ∃ z : ℂ, a = z • 1
  · -- all arc algebras are scalar, and two localised endomorphisms are never disjoint
    obtain ⟨I₀, hI₀⟩ := hA
    have hscal := hadd.forall_scalar_of_scalar A hR I₀ hI₀
    have hS : S.card ≤ 1 := Finset.card_le_one.2 fun i _ j _ ↦ by
      by_contra hij
      refine one_ne_zero (hdσ i j hij 1 fun J hJ a ha ↦ ?_)
      obtain ⟨z, rfl⟩ := hscal J a ha
      rw [(hσ i).rep.map_smul J hJ z 1 (one_mem _), (hσ i).rep.map_one,
        (hσ j).rep.map_smul J hJ z 1 (one_mem _), (hσ j).rep.map_one]
      rfl
    have h := hE.card_mul_le_one hb (ι := Unit) (u := fun _ ↦ 1) (s := fun _ ↦ 1)
      (fun _ ↦ one_mem _) (fun _ ↦ one_mem _) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun _ ↦ one_mem _) (fun _ ↦ by simp) fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
    calc (S.card : ℝ) * c ≤ 1 * c := by gcongr; exact_mod_cast hS
      _ ≤ 1 := by simpa using h
  push Not at hA
  obtain ⟨s, hsI, hss, -⟩ := hs.exists_isometries A hA I₁
  have hIN {x : H →L[ℂ] H} (hx : x ∈ A.algebras I₁) := A.left_le_twoArcAlgebra I₁ I₂ hx
  let e : S ↪ ℕ := (Fintype.equivFin S).toEmbedding.trans Fin.valEmbedding
  have h := hE.card_mul_le_one hb (ι := S) (u := fun i ↦ w i) (s := fun i ↦ s (e i))
    (fun i ↦ hwM i) (fun i ↦ hw i) (fun i j hij ↦ ?_) (fun i ↦ hIN (hsI _))
    (fun i ↦ by simp [hss]) fun i j hij ↦ by simp [hss, e.injective.ne hij]
  · simpa using h
  -- the value of the expectation intertwines two disjoint endomorphisms
  have hij' : (i : ι) ≠ j := Subtype.coe_injective.ne hij
  have hx := mul_mem (star_mem (hwM i)) (hwM j)
  refine (hdσ j i hij'.symm).eq_zero_of_mem_twoArcAlgebra hadd (hs.hasSpatialSplit A hR hadd hH)
    h₁₂ (hσ j) (hσ i) (hE.mem _ hx) fun a ha ↦ ?_
  have ha' (k : ι) := hIN ((hσ k).endo I₁ h₁ le_rfl a ha)
  have hwi : star (w i) * a = σ i a * star (w i) := by
    have h := congr(star $(hwσ i _ (star_mem ha)))
    rw [star_mul, star_mul, star_star, (hσ i).rep.map_star I₁ h₁ a ha, star_star] at h
    exact h.symm
  have h₃ := hE.bimodule 1 (one_mem _) _ hx _ (ha' j)
  have h₄ := hE.bimodule _ (ha' i) _ hx 1 (one_mem _)
  rw [one_mul, one_mul] at h₃
  rw [mul_one, mul_one] at h₄
  rw [← h₃, ← h₄, mul_assoc, hwσ j a ha, ← mul_assoc, hwi, mul_assoc]

end CircleNet
end CftAnyons
