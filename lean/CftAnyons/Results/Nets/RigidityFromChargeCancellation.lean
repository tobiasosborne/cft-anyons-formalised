/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargeCancellation
public import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Results.Nets.LineIntervalDuality

/-! # Local rigidity is charge cancellation for localised endomorphisms

Module `rigidity-from-charge-cancellation`. Local rigidity gives charge cancellation for every net
on the circle. Conversely, line duality makes a representation with the criterion for sectors, in
the chart of one criterion unitary, a transportable localised endomorphism. It also makes the
transporters of the cancelling endomorphism local, so this endomorphism can be moved into any
bounded arc. Haag duality, strong additivity and inner continuity enter only through line duality.
-/

@[expose] public section

open Set

namespace CftAnyons.CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-- A map that is unitarily equivalent to a transportable one on the bounded arcs is
transportable. -/
private theorem IsTransportable.of_unitary {η₀ η : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : A.IsTransportable η₀) {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hi : ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, u * η₀ a = η a * u) :
    A.IsTransportable η := by
  intro L hL
  obtain ⟨η', w, hη', hw, hi'⟩ := h L hL
  refine ⟨η', w * star u, hη', mul_mem hw (Unitary.star_mem hu), fun J hJ a ha ↦ ?_⟩
  have e : star u * η a = η₀ a * star u := by
    calc star u * η a = star u * (η a * u) * star u := by
          rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
      _ = η₀ a * star u := by
          rw [← hi J hJ a ha, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  rw [mul_assoc, e, ← mul_assoc, hi' J hJ a ha, mul_assoc]

/-! ### From local rigidity to charge cancellation -/

/-- Local rigidity gives charge cancellation, with no other hypothesis on the net.
`module: rigidity-from-charge-cancellation.iff` -/
theorem HasLocalRigidity.hasChargeCancellation (h : A.HasLocalRigidity) :
    A.HasChargeCancellation := by
  intro ρ I hρ hρt
  -- The transporters of `ρ` give the criterion.
  obtain ⟨ρ₁, I₁, S, -, -, hS, hint, hconj⟩ := h ρ hρ.rep fun L hL ↦ by
    obtain ⟨ρ', u, hρ', hu, hi⟩ := hρt L hL
    refine ⟨star u, Unitary.star_mem hu, fun J hJ hd a ha ↦ ?_⟩
    have hu' : u * ρ a = a * u := by rw [hi J hJ a ha, hρ'.localised J hJ hd a ha]
    rw [star_star, mul_assoc, ← hu', ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  have hC := ProperArc.isBounded_ofIoo 0 1 one_pos
  obtain ⟨η, R, hη, hηt, hR, hc⟩ := hconj _ hC
  refine ⟨η, _, S * R, hη, hηt, ?_, fun J hJ a ha ↦ ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star S), hS, one_mul, hR]
  · obtain ⟨L, hL, hCL, hJL⟩ := ProperArc.exists_bounded_superarc hC hJ
    rw [← mul_assoc, hint L hL _ (hη.endo L hL hCL a (A.algebras.monotone hJL ha)), mul_assoc,
      hc J hJ a ha, mul_assoc]

/-! ### From charge cancellation to local rigidity -/

/-- Line duality: an operator that commutes with the algebras of the bounded arcs disjoint from the
bounded arc `J` lies in the algebra of `J`. -/
private theorem mem_algebras_of_line (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) {J : ProperArc} (hJ : J.IsBounded) {c : H →L[ℂ] H}
    (hc : ∀ M : ProperArc, M.IsBounded → Disjoint (M : Set (OnePoint ℝ)) J →
      ∀ b ∈ A.algebras M, Commute b c) : c ∈ A.algebras J := by
  obtain ⟨p, q, hpq, rfl⟩ := hJ.eq_ofIoo
  rw [← SetLike.mem_coe, ← VonNeumannAlgebra.centralizer_centralizer,
    A.commutant_ofIoo_eq_line hH hadd hin p q hpq, centralizer_centralizer_centralizer]
  refine mem_centralizer_iff.2 fun b hb ↦ ?_
  simp only [mem_iUnion] at hb
  obtain ⟨x, y, hxy, hd, hb⟩ := hb
  refine hc _ (ProperArc.isBounded_ofIoo x y hxy) ?_ b hb
  rwa [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]

/-- A representation that a unitary `V` identifies with the identity off the bounded arc `I` is an
endomorphism localised in `I`, in the chart of `V`. -/
private theorem isLocalisedIn_conj (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) {π : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hπ : A.IsLocallyNormalRep {J | J.IsBounded} π) {I : ProperArc} (hI : I.IsBounded)
    {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H))
    (h : ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
      ∀ a ∈ A.algebras J, π a = V * a * star V) :
    A.IsLocalisedIn (fun a ↦ star V * π a * V) I := by
  have hrep : A.IsLocallyNormalRep {J | J.IsBounded} (fun a ↦ star V * π a * V) := by
    simpa using hπ.conj ⟨star V, Unitary.star_mem hV⟩
  have hloc (J : ProperArc) (hJ : J.IsBounded) (hd : Disjoint (J : Set (OnePoint ℝ)) I)
      (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) : star V * π a * V = a := by
    rw [h J hJ hd a ha, mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem hV, mul_one,
      ← mul_assoc, Unitary.star_mul_self_of_mem hV, one_mul]
  refine ⟨hI, hrep, hloc, fun J hJ hIJ a ha ↦ ?_⟩
  refine mem_algebras_of_line hH hadd hin hJ fun M hM hd b hb ↦ ?_
  obtain ⟨L, hL, hJL, hML⟩ := ProperArc.exists_bounded_superarc hJ hM
  have haL := A.algebras.monotone hJL ha
  have hbL := A.algebras.monotone hML hb
  have h₁ := hrep.map_mul L hL b hbL a haL
  have h₂ := hrep.map_mul L hL a haL b hbL
  simp only [hloc M hM (hd.mono_right hIJ) b hb] at h₁ h₂
  exact h₁.symm.trans ((congrArg (star V * π · * V) (A.locality hd b hb a ha).eq).trans h₂)

/-- An endomorphism `η₀` that cancels the localised `ρ` can be moved into any bounded arc. -/
private theorem exists_cancelling_in (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) {ρ η₀ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hρ : A.IsLocallyNormalRep {J | J.IsBounded} ρ) {C₀ : ProperArc} (hη₀ : A.IsLocalisedIn η₀ C₀)
    (hη₀t : A.IsTransportable η₀) {T : H →L[ℂ] H} (hT : star T * T = 1)
    (hc : ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η₀ a) * T = T * a)
    {C : ProperArc} (hC : C.IsBounded) :
    ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (R : H →L[ℂ] H),
      A.IsLocalisedIn η C ∧ A.IsTransportable η ∧ star R * R = 1 ∧
        ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η a) * R = R * a := by
  obtain ⟨η, u, hη, hu, hi⟩ := hη₀t C hC
  -- The transporter is local, so `ρ` acts on it.
  obtain ⟨L, hL, hC₀L, hCL⟩ := ProperArc.exists_bounded_superarc hη₀.bounded hC
  have huL : u ∈ A.algebras L := mem_algebras_of_line hH hadd hin hL fun M hM hd b hb ↦ by
    have hub := hi M hM b hb
    rw [hη₀.localised M hM (hd.mono_right hC₀L) b hb,
      hη.localised M hM (hd.mono_right hCL) b hb] at hub
    exact hub.symm
  have hρu : star (ρ u) * ρ u = 1 := by
    rw [← hρ.map_star L hL u huL, ← hρ.map_mul L hL _ (star_mem huL) _ huL,
      Unitary.star_mul_self_of_mem hu, hρ.map_one]
  refine ⟨η, ρ u * T, hη, hη₀t.of_unitary hu hi, ?_, fun J hJ a ha ↦ ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star (ρ u)), hρu, one_mul, hT]
  · obtain ⟨L', hL', hLL', hJL'⟩ := ProperArc.exists_bounded_superarc hL hJ
    have haL := A.algebras.monotone hJL' ha
    have huL' := A.algebras.monotone hLL' huL
    have hη₀a := hη₀.endo L' hL' (hC₀L.trans hLL') a haL
    have hηa := hη.endo L' hL' (hCL.trans hLL') a haL
    rw [← mul_assoc, ← hρ.map_mul L' hL' _ hηa _ huL', ← hi J hJ a ha,
      hρ.map_mul L' hL' _ huL' _ hη₀a, mul_assoc (ρ u), hc J hJ a ha, ← mul_assoc]

/-- Charge cancellation gives local rigidity for Haag dual, strongly additive and inner continuous
nets. `module: rigidity-from-charge-cancellation.iff` -/
theorem HasChargeCancellation.hasLocalRigidity (h : A.HasChargeCancellation) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) : A.HasLocalRigidity := by
  intro π hπ hcrit
  choose! V hV hVπ using hcrit
  have hρ (I : ProperArc) (hI : I.IsBounded) :=
    isLocalisedIn_conj hH hadd hin hπ hI (hV I hI) (hVπ I hI)
  have hI₀ := ProperArc.isBounded_ofIoo 0 1 one_pos
  set I₀ := ProperArc.ofIoo 0 1 one_pos
  have hcancel (I : ProperArc) (hI : I.IsBounded) (b : H →L[ℂ] H) :
      V I * (star (V I) * b) = b := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (hV I hI), one_mul]
  have hρt : A.IsTransportable (fun a ↦ star (V I₀) * π a * V I₀) := fun L hL ↦
    ⟨_, star (V L) * V I₀, hρ L hL, mul_mem (Unitary.star_mem (hV L hL)) (hV I₀ hI₀),
      fun J hJ a ha ↦ by simp only [mul_assoc, hcancel I₀ hI₀, hcancel L hL]⟩
  obtain ⟨η₀, C₀, T, hη₀, hη₀t, hT, hc⟩ := h _ I₀ (hρ I₀ hI₀) hρt
  exact ⟨_, I₀, V I₀, hρ I₀ hI₀, hρt, Unitary.star_mul_self_of_mem (hV I₀ hI₀),
    fun J hJ a ha ↦ by simp only [mul_assoc, hcancel I₀ hI₀],
    fun C hC ↦ exists_cancelling_in hH hadd hin (hρ I₀ hI₀).rep hη₀ hη₀t hT hc hC⟩

/-- For Haag dual, strongly additive and inner continuous nets local rigidity is charge
cancellation. `module: rigidity-from-charge-cancellation.iff` -/
theorem hasLocalRigidity_iff_hasChargeCancellation (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) :
    A.HasLocalRigidity ↔ A.HasChargeCancellation :=
  ⟨fun h ↦ h.hasChargeCancellation, fun h ↦ h.hasLocalRigidity hH hadd hin⟩

/-- Charge cancellation applies to a transportable map that is not localised, in every net.
`db: circle-net-charge-cancellation` -/
theorem HasChargeCancellation.of_transportable (h : A.HasChargeCancellation)
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsTransportable ρ) :
    ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (C : ProperArc) (T : H →L[ℂ] H),
      A.IsLocalisedIn η C ∧ A.IsTransportable η ∧ star T * T = 1 ∧
        ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η a) * T = T * a := by
  obtain ⟨ρ', u, hρ', hu, hi⟩ := hρ _ (ProperArc.isBounded_ofIoo 0 1 one_pos)
  obtain ⟨η, C, T, hη, hηt, hT, hc⟩ := h ρ' _ hρ' (hρ.of_unitary hu hi)
  refine ⟨η, C, star u * T, hη, hηt, ?_, fun J hJ a ha ↦ ?_⟩
  · rw [star_mul, star_star, mul_assoc, ← mul_assoc u, Unitary.mul_star_self_of_mem hu, one_mul, hT]
  · obtain ⟨L, hL, hCL, hJL⟩ := ProperArc.exists_bounded_superarc hη.bounded hJ
    have hu' := hi L hL _ (hη.endo L hL hCL a (A.algebras.monotone hJL ha))
    have hρu : ρ (η a) * star u = star u * ρ' (η a) := by
      calc ρ (η a) * star u = star u * (u * ρ (η a)) * star u := by
            rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
        _ = star u * ρ' (η a) := by
            rw [hu', mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
    rw [← mul_assoc, hρu, mul_assoc, hc J hJ a ha, mul_assoc]

end CftAnyons.CircleNet
