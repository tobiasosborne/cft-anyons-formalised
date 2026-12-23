/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.RotationWeightSpace

/-!
# The vacuum has conformal weight zero

Module `mobius-sector-vacuum`. The identity representation of an irreducible local Möbius-covariant
net, with its representation of the Möbius group pulled back to the covering group, is an
irreducible Möbius covariant sector with positive energy, and its conformal weight is zero.

## Main results

* `CftAnyons.LocalMobiusNet.isMobiusSector_vacuum`
-/

@[expose] public section

open Set

namespace CftAnyons

open mobiusCover

/-- The vacuum sector of an irreducible local Möbius-covariant net is an irreducible Möbius
covariant sector with positive energy and conformal weight `0`. Its representation of the covering
group has trace-class heat if the rotations of the net have it.
`module: mobius-sector-vacuum.vacuum` -/
theorem LocalMobiusNet.isMobiusSector_vacuum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H}
    (hirr : A.toCircleNet.IsIrreducible) :
    A.IsMobiusSector (fun _ a ↦ a) (A.U.comp toMobius) ∧
      HasConformalWeight (A.U.comp toMobius) 0 ∧
      (HasTraceClassRotationHeat A.U → HasTraceClassHeat (A.U.comp toMobius)) := by
  have hrot : ∀ x : ℝ, (A.U.comp toMobius) (rot x) = A.U (mobiusRot (2 * Real.pi * x)) :=
      fun x ↦ by rw [MonoidHom.comp_apply, mobiusCover.toMobius_rot]
  have hint : ∀ n : ℤ, coverWeightSpace (A.U.comp toMobius) n = rotationWeightSpace A.U n := by
    intro n
    ext ξ
    constructor
    · intro h θ
      have := h (θ / (2 * Real.pi))
      rw [hrot, show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp] at this
      rw [this]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    · intro h x
      have := h (2 * Real.pi * x)
      rw [hrot, this]
      congr 2
      push_cast
      ring
  have hnat : ∀ a : ℝ, coverWeightSpace (A.U.comp toMobius) a ≠ ⊥ → ∃ n : ℕ, a = n := by
    intro a ha
    obtain ⟨ξ, hξ, h0⟩ := (Submodule.ne_bot_iff _).1 ha
    have h1 := hξ 1
    have hr1 : (A.U.comp toMobius) (rot 1) = 1 := by
      rw [hrot, mul_one, mobiusRot_two_pi, map_one]
    rw [hr1] at h1
    have h2 : Complex.exp (2 * Real.pi * a * (1 : ℝ) * Complex.I) = 1 := by
      have h3 : (Complex.exp (2 * Real.pi * a * (1 : ℝ) * Complex.I) - 1) • ξ = 0 := by
        rw [sub_smul, ← h1]; simp
      exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h0)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have han : a = n := by
      have : (a : ℂ) = n := by
        have h4 : (2 * Real.pi * Complex.I) * (a : ℂ) = (2 * Real.pi * Complex.I) * n := by
          rw [mul_comm _ (n : ℂ), ← hn]; push_cast; ring
        exact mul_left_cancel₀ (by simp [hpi]) h4
      exact_mod_cast this
    have hn0 : 0 ≤ n := by
      by_contra hneg
      rw [han, hint] at hξ
      exact h0 (A.positiveEnergy n (not_le.1 hneg) ξ hξ)
    exact ⟨n.toNat, by rw [han]; exact_mod_cast (Int.toNat_of_nonneg hn0).symm⟩
  have hΩ : A.vacuum ≠ 0 := by
    intro h
    have := A.vacuum_norm
    simp [h] at this
  refine ⟨⟨⟨⟨A.vacuum, 0, hΩ⟩⟩, ⟨fun I _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ rfl⟩,
    fun J ↦ ⟨.refl ℂ H, fun _ _ _ ↦ rfl⟩, ?_, fun ξ ↦ ?_, fun _ _ _ _ ↦ rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; rfl)
    intro I _ r
    exact continuous_id.continuousOn
  · intro T hT
    obtain ⟨c, hc⟩ := hirr (Set.mem_centralizer_iff.2 fun a ha ↦ by
      obtain ⟨I, hI⟩ := Set.mem_iUnion.1 ha
      exact (hT I a hI).symm.eq)
    exact ⟨c, hc.symm⟩
  · exact (A.stronglyContinuous ξ).comp mobiusCover.continuous_toMobius
  · intro a ha
    by_contra h
    obtain ⟨n, rfl⟩ := hnat a h
    exact absurd ha (not_lt.2 n.cast_nonneg)
  · refine (Submodule.ne_bot_iff _).2 ⟨A.vacuum, fun x ↦ ?_, hΩ⟩
    rw [hrot, A.vacuum_invariant]; simp
  · intro a ha
    obtain ⟨n, rfl⟩ := hnat a ha
    exact n.cast_nonneg
  · intro ht
    refine ⟨fun a ↦ ?_, fun t hpos ↦ ?_⟩
    · by_cases h : coverWeightSpace (A.U.comp toMobius) a = ⊥
      · rw [h]; infer_instance
      · obtain ⟨n, rfl⟩ := hnat a h
        have := ht.finiteDimensional n
        have e := hint n
        push_cast at e
        rw [e]; exact this
    · refine (Function.Injective.summable_iff (g := fun n : ℕ ↦ (n : ℝ)) Nat.cast_injective ?_).1 ?_
      · intro a ha
        have : coverWeightSpace (A.U.comp toMobius) a = ⊥ := by
          by_contra h
          obtain ⟨n, rfl⟩ := hnat a h
          exact ha ⟨n, rfl⟩
        rw [this]; simp
      · refine (ht.summable t hpos).congr fun n ↦ ?_
        have e := hint n
        push_cast at e
        change _ = (Module.finrank ℂ (coverWeightSpace (A.U.comp toMobius) (n : ℝ)) : ℝ) * _
        rw [e]

end CftAnyons
