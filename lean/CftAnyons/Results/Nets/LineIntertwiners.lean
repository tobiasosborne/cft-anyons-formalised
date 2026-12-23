/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LineIntertwiner
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.LineIntervalDuality

/-!
# Intertwiners of localised endomorphisms on the line

Module `line-intertwiners`. Haag duality on the line follows from Haag duality on the circle,
strong additivity and inner continuity. It makes intertwiners of localised endomorphisms local, so
that a localised endomorphism acts on them, and composites of localised transportable endomorphisms
are transportable. Endomorphisms localised in disjoint bounded arcs commute, by strong additivity,
and the identity has only scalar intertwiners in an irreducible, strongly additive and inner
continuous net.
-/

@[expose] public section

open Set

namespace CftAnyons.CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-- Haag duality, strong additivity and inner continuity on the circle give Haag duality on the
line. `module: line-intertwiners.line_duality` -/
theorem IsHaagDual.hasLineDuality (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) : A.HasLineDuality where
  mem_of_commute J hJ c hc := by
    obtain ⟨p, q, hpq, rfl⟩ := hJ.eq_ofIoo
    rw [← SetLike.mem_coe, ← VonNeumannAlgebra.centralizer_centralizer,
      A.commutant_ofIoo_eq_line hH hadd hin p q hpq, centralizer_centralizer_centralizer]
    refine mem_centralizer_iff.2 fun b hb ↦ ?_
    simp only [mem_iUnion] at hb
    obtain ⟨x, y, hxy, hd, hb⟩ := hb
    refine hc _ (ProperArc.isBounded_ofIoo x y hxy) ?_ b hb
    rwa [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]

/-- An intertwiner of localised endomorphisms lies in the algebra of every bounded arc that contains
both localisations. `module: line-intertwiners.local` -/
theorem IsIntertwiner.mem_algebras [A.HasLineDuality] {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {T : H →L[ℂ] H} (hT : A.IsIntertwiner ρ σ T) {I K J : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (hσ : A.IsLocalisedIn σ K) (hJ : J.IsBounded) (hI : I ≤ J) (hK : K ≤ J) :
    T ∈ A.algebras J := by
  refine HasLineDuality.mem_of_commute J hJ T fun M hM hd b hb ↦ ?_
  have h := hT M hM b hb
  rw [hρ.localised M hM (hd.mono_right hI) b hb, hσ.localised M hM (hd.mono_right hK) b hb] at h
  exact h.symm

/-! ### Disjoint localisations -/

/-- A bounded arc that misses the end points of an interval lies in it or is disjoint from it. -/
private theorem le_or_disjoint_ofIoo {K : ProperArc} (hK : K.IsBounded) {a b : ℝ} (hab : a < b)
    (ha : (a : OnePoint ℝ) ∉ K) (hb : (b : OnePoint ℝ) ∉ K) :
    K ≤ .ofIoo a b hab ∨ Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a b hab) := by
  obtain ⟨p, q, hpq, rfl⟩ := hK.eq_ofIoo
  rw [← SetLike.mem_coe, ProperArc.coe_ofIoo, OnePoint.coe_injective.mem_set_image, mem_Ioo,
    not_and_or, not_lt, not_lt] at ha hb
  change (ProperArc.ofIoo p q hpq : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo a b hab ∨ _
  simp only [ProperArc.coe_ofIoo, image_subset_image_iff OnePoint.coe_injective,
    disjoint_image_iff OnePoint.coe_injective]
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact .inr (disjoint_left.2 fun x hx hx' ↦ (hb.trans_lt hx.1).not_gt hx'.2)
    · exact .inl (Ioo_subset_Ioo ha hb)
  · exact .inr (disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_le ha).not_gt hx'.1)

/-- Endomorphisms localised in disjoint bounded arcs commute on the algebras of the bounded arcs.
`module: line-intertwiners.comm` -/
theorem IsStronglyAdditive.comp_comm_of_disjoint (hadd : A.IsStronglyAdditive)
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I K J : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (hσ : A.IsLocalisedIn σ K) (hd : Disjoint (I : Set (OnePoint ℝ)) K) (hJ : J.IsBounded)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras J) : ρ (σ a) = σ (ρ a) := by
  obtain ⟨L, hL, hIL, hKL⟩ := ProperArc.exists_bounded_superarc hρ.bounded hσ.bounded
  obtain ⟨M, hM, hLM, hJM⟩ := ProperArc.exists_bounded_superarc hL hJ
  have hIM := hIL.trans hLM
  have hKM := hKL.trans hLM
  have hsub : {M} ⊆ {J : ProperArc | J.IsBounded} := singleton_subset_iff.2 hM
  obtain ⟨a₀, b₀, hab, rfl⟩ := hρ.bounded.eq_ofIoo
  obtain ⟨c₀, d₀, hcd, rfl⟩ := hσ.bounded.eq_ofIoo
  refine hadd.eqOn_of_finite M (F := {(a₀ : OnePoint ℝ), (b₀ : OnePoint ℝ), (c₀ : OnePoint ℝ),
    (d₀ : OnePoint ℝ)}) (by simp) ((hρ.comp hσ hIM hKM hM).rep.mono hsub)
    ((hσ.comp hρ hKM hIM hM).rep.mono hsub) (fun N hNM hN b hb ↦ ?_) (A.algebras.monotone hJM ha)
  have hNb : N.IsBounded := fun h ↦ hM (closure_mono hNM h)
  have hF {x : ℝ} (hx : (x : OnePoint ℝ) ∈ ({(a₀ : OnePoint ℝ), (b₀ : OnePoint ℝ),
      (c₀ : OnePoint ℝ), (d₀ : OnePoint ℝ)} : Set (OnePoint ℝ))) : (x : OnePoint ℝ) ∉ N :=
    disjoint_right.1 hN hx
  change ρ (σ b) = σ (ρ b)
  rcases le_or_disjoint_ofIoo hNb hab (hF (by simp)) (hF (by simp)) with hNI | hNI
  · have hb' := A.algebras.monotone hNI hb
    rw [hσ.localised _ hNb (hd.mono_left hNI) b hb,
      hσ.localised _ hρ.bounded hd _ (hρ.endo _ hρ.bounded le_rfl b hb')]
  · rw [hρ.localised _ hNb hNI b hb]
    rcases le_or_disjoint_ofIoo hNb hcd (hF (by simp)) (hF (by simp)) with hNK | hNK
    · exact hρ.localised _ hσ.bounded hd.symm _
        (hσ.endo _ hσ.bounded le_rfl b (A.algebras.monotone hNK hb))
    · rw [hσ.localised _ hNb hNK b hb, hρ.localised _ hNb hNI b hb]

/-! ### The identity and transport -/

/-- In an irreducible, strongly additive and inner continuous net every intertwiner from the
identity to the identity is a scalar. `module: line-intertwiners.scalar` -/
theorem IsIrreducible.exists_eq_smul_one_of_isIntertwiner_id (hirr : A.IsIrreducible)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) {T : H →L[ℂ] H}
    (hT : A.IsIntertwiner id id T) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := A.line_irreducible hirr hadd hin (mem_centralizer_iff.2 fun b hb ↦ by
    simp only [mem_iUnion] at hb
    obtain ⟨x, y, hxy, hb⟩ := hb
    exact (hT _ (ProperArc.isBounded_ofIoo x y hxy) b hb).symm)
  exact ⟨c, hc.symm⟩

/-- A map that a unitary intertwines with a transportable one is transportable.
`module: line-intertwiners.transport` -/
theorem IsTransportable.of_isIntertwiner {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : A.IsTransportable ρ) {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hi : A.IsIntertwiner ρ σ u) : A.IsTransportable σ := by
  intro L hL
  obtain ⟨ρ', v, hρ', hv, hi'⟩ := h L hL
  refine ⟨ρ', v * star u, hρ', mul_mem hv (Unitary.star_mem hu), fun J hJ a ha ↦ ?_⟩
  have e : star u * σ a = ρ a * star u := by
    calc star u * σ a = star u * (σ a * u) * star u := by
          rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
      _ = ρ a * star u := by
          rw [← hi J hJ a ha, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  rw [mul_assoc, e, ← mul_assoc, hi' J hJ a ha, mul_assoc]

/-- The composite of two localised transportable endomorphisms is transportable.
`module: line-intertwiners.transport_comp` -/
theorem IsTransportable.comp [A.HasLineDuality] {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {I K : ProperArc} (hρ : A.IsLocalisedIn ρ I) (hσ : A.IsLocalisedIn σ K)
    (hρt : A.IsTransportable ρ) (hσt : A.IsTransportable σ) : A.IsTransportable (ρ ∘ σ) := by
  intro L hL
  obtain ⟨ρ', u, hρ', hu, hi⟩ := hρt L hL
  obtain ⟨σ', v, hσ', hv, hj⟩ := hσt L hL
  obtain ⟨U, hU, hKU, hLU⟩ := ProperArc.exists_bounded_superarc hσ.bounded hL
  -- The transporter of `σ` is local, so `ρ` acts on it.
  have hvU : v ∈ A.algebras U := IsIntertwiner.mem_algebras hj hσ hσ' hU hKU hLU
  have hρv : ρ v ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, ← hρ.rep.map_star U hU v hvU,
      ← hρ.rep.map_mul U hU _ (star_mem hvU) _ hvU, ← hρ.rep.map_mul U hU _ hvU _ (star_mem hvU),
      Unitary.star_mul_self_of_mem hv, Unitary.mul_star_self_of_mem hv]
    exact ⟨hρ.rep.map_one, hρ.rep.map_one⟩
  refine ⟨ρ' ∘ σ', u * ρ v, hρ'.comp hσ' le_rfl le_rfl hL, mul_mem hu hρv, fun J hJ a ha ↦ ?_⟩
  obtain ⟨M, hM, hUM, hJM⟩ := ProperArc.exists_bounded_superarc hU hJ
  have haM := A.algebras.monotone hJM ha
  have hvM := A.algebras.monotone hUM hvU
  have hσa := hσ.endo M hM (hKU.trans hUM) a haM
  have hσ'a := hσ'.endo M hM (hLU.trans hUM) a haM
  simp only [Function.comp_apply]
  rw [mul_assoc, ← hρ.rep.map_mul M hM _ hvM _ hσa, hj J hJ a ha,
    hρ.rep.map_mul M hM _ hσ'a _ hvM, ← mul_assoc, hi M hM _ hσ'a, mul_assoc]

end CftAnyons.CircleNet
