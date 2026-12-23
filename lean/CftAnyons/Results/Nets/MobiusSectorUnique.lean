/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
import CftAnyons.ForMathlib.OneParameterWeights
import CftAnyons.Results.Nets.MobiusCover
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The representation of the covering group in a sector is unique

Module `mobius-sector-unique`. In an irreducible Möbius covariant sector the observables determine
the representation of the covering group: two implementations differ by a character, and the
covering group is perfect. So the conformal weight depends only on the unitary class of the
observables. For the rotations alone the freedom is exactly one real phase `exp (2πicx)`.

## Main results

* `CftAnyons.LocalMobiusNet.IsMobiusSector.map_apply`: a unitary that intertwines the observables
  intertwines the representations of the covering group.
* `CftAnyons.LocalMobiusNet.IsMobiusSector.unique`: the representation is unique.
* `CftAnyons.LocalMobiusNet.IsMobiusSector.exists_eq_exp_smul`: the freedom in the rotations.
-/

@[expose] public section

namespace CftAnyons

open mobiusCover

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H}

private theorem star_apply_apply (u : unitary (K →L[ℂ] K)) (ξ : K) :
    star (u : K →L[ℂ] K) ((u : K →L[ℂ] K) ξ) = ξ :=
  congr($(Unitary.coe_star_mul_self u) ξ)

private theorem apply_star_apply (u : unitary (K →L[ℂ] K)) (ξ : K) :
    (u : K →L[ℂ] K) (star (u : K →L[ℂ] K) ξ) = ξ :=
  congr($(Unitary.coe_mul_star_self u) ξ)

private theorem apply_ne_zero (u : unitary (K →L[ℂ] K)) {ξ : K} (hξ : ξ ≠ 0) :
    (u : K →L[ℂ] K) ξ ≠ 0 := fun h ↦ hξ <| by
  rw [← star_apply_apply u ξ, h, map_zero]

/-- The unitary `u` implements the Möbius transformation `p` on the observables `π` of `A`. -/
private def Implements (A : LocalMobiusNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (p : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (u : unitary (K →L[ℂ] K)) : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, (u : K →L[ℂ] K) * π I a * star (u : K →L[ℂ] K) =
    π (p • I) ((A.U p : H →L[ℂ] H) * a * star (A.U p : H →L[ℂ] H))

private theorem Implements.apply {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {p : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ} {u : unitary (K →L[ℂ] K)}
    (hu : Implements A π p u) {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) (ξ : K) :
    (u : K →L[ℂ] K) (π I a ξ) =
      π (p • I) ((A.U p : H →L[ℂ] H) * a * star (A.U p : H →L[ℂ] H)) ((u : K →L[ℂ] K) ξ) := by
  rw [← hu I a ha]
  change _ = (u : K →L[ℂ] K) (π I a (star (u : K →L[ℂ] K) ((u : K →L[ℂ] K) ξ)))
  rw [star_apply_apply]

/-- Two unitaries that implement the same transformation on equivalent irreducible families of
observables agree up to a scalar. -/
private theorem Implements.exists_smul {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hirr : ∀ T : K' →L[ℂ] K', (∀ I, ∀ a ∈ A.algebras I, Commute T (π' I a)) →
      ∃ c : ℂ, T = c • 1)
    (W : K ≃ₗᵢ[ℂ] K') (hW : ∀ I : ProperArc, ∀ a ∈ A.algebras I, ∀ ξ, W (π I a ξ) = π' I a (W ξ))
    {p : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ} {u : unitary (K →L[ℂ] K)}
    {u' : unitary (K' →L[ℂ] K')} (hu : Implements A π p u) (hu' : Implements A π' p u') :
    ∃ c : ℂ, ∀ ξ, W ((u : K →L[ℂ] K) ξ) = c • (u' : K' →L[ℂ] K') (W ξ) := by
  obtain ⟨c, hc⟩ := hirr (star (u' : K' →L[ℂ] K') ∘L (W : K →L[ℂ] K') ∘L (u : K →L[ℂ] K) ∘L
    (W.symm : K' →L[ℂ] K)) fun I a ha ↦ by
      ext ζ
      change star (u' : K' →L[ℂ] K') (W ((u : K →L[ℂ] K) (W.symm (π' I a ζ)))) =
        π' I a (star (u' : K' →L[ℂ] K') (W ((u : K →L[ℂ] K) (W.symm ζ))))
      have hs : W.symm (π' I a ζ) = π I a (W.symm ζ) := by
        rw [W.symm_apply_eq, hW I a ha, W.apply_symm_apply]
      rw [hs, hu.apply ha, hW _ _ ((A.mem_algebras_iff_conj_mem _ _ _).mp ha),
        ← star_apply_apply u' (π' I a _), hu'.apply ha, apply_star_apply]
  refine ⟨c, fun ξ ↦ ?_⟩
  have h : star (u' : K' →L[ℂ] K') (W ((u : K →L[ℂ] K) (W.symm (W ξ)))) = c • W ξ :=
    congr($hc (W ξ))
  rw [W.symm_apply_apply] at h
  rw [← map_smul, ← h, apply_star_apply]

end

namespace LocalMobiusNet.IsMobiusSector

/-- Let `(π, V)` and `(π', V')` be irreducible Möbius covariant sectors with positive energy of the
same local Möbius-covariant net, and let the unitary `W` intertwine the observables `π` and `π'` of
every proper arc. Then `W` intertwines the representations `V` and `V'` of the covering group, and a
real number is the conformal weight of `V` if and only if it is the one of `V'`.
`module: mobius-sector-unique.class` -/
theorem map_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} {V' : mobiusCover →* unitary (K' →L[ℂ] K')}
    (hV : A.IsMobiusSector π V) (hV' : A.IsMobiusSector π' V') (W : K ≃ₗᵢ[ℂ] K')
    (hW : ∀ I : ProperArc, ∀ a ∈ A.algebras I, ∀ ξ, W (π I a ξ) = π' I a (W ξ)) :
    (∀ g ξ, W ((V g : K →L[ℂ] K) ξ) = (V' g : K' →L[ℂ] K') (W ξ)) ∧
      ∀ h : ℝ, HasConformalWeight V h ↔ HasConformalWeight V' h := by
  have := hV'.nontrivial
  choose χ hχ using fun g ↦
    Implements.exists_smul hV'.irreducible W hW (hV.covariant g) (hV'.covariant g)
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : K')
  have hmul (g h : mobiusCover) : χ (g * h) = χ g * χ h := by
    have e := hχ (g * h) (W.symm ζ)
    have e1 : W ((V (g * h) : K →L[ℂ] K) (W.symm ζ)) =
        W ((V g : K →L[ℂ] K) ((V h : K →L[ℂ] K) (W.symm ζ))) := by rw [map_mul]; rfl
    have e2 : (V' (g * h) : K' →L[ℂ] K') ζ = (V' g : K' →L[ℂ] K') ((V' h : K' →L[ℂ] K') ζ) := by
      rw [map_mul]; rfl
    rw [e1, hχ g, hχ h, map_smul, smul_smul, W.apply_symm_apply, e2] at e
    exact (smul_left_injective ℂ (apply_ne_zero _ (apply_ne_zero _ hζ)) e).symm
  have hone : χ 1 = 1 := by
    have e := hχ 1 (W.symm ζ)
    rw [map_one, map_one, W.apply_symm_apply] at e
    refine (smul_left_injective ℂ hζ (Eq.trans ?_ e)).symm
    exact (one_smul ℂ ζ).trans (W.apply_symm_apply ζ).symm
  let φ : mobiusCover →* ℂ := { toFun := χ, map_one' := hone, map_mul' := hmul }
  have htriv (g : mobiusCover) : χ g = 1 := by
    have hker : (⊤ : Subgroup mobiusCover) ≤ φ.toHomUnits.ker := by
      rw [← mobiusCover.isPerfect.commutator_eq_top]
      exact Group.Abelianization.commutator_le_ker _
    exact congrArg Units.val (MonoidHom.mem_ker.mp (hker (Subgroup.mem_top g)))
  have key (g ξ) : W ((V g : K →L[ℂ] K) ξ) = (V' g : K' →L[ℂ] K') (W ξ) := by
    rw [hχ, htriv, one_smul]
  have hmem (a : ℝ) (ξ : K) : ξ ∈ coverWeightSpace V a ↔ W ξ ∈ coverWeightSpace V' a := by
    simp_rw [mem_coverWeightSpace, ← key, ← map_smul, W.injective.eq_iff]
  have hset : {a : ℝ | coverWeightSpace V a ≠ ⊥} = {a : ℝ | coverWeightSpace V' a ≠ ⊥} := by
    ext a
    simp only [Set.mem_ofPred_eq, ne_eq, Submodule.eq_bot_iff, W.surjective.forall, ← hmem,
      map_eq_zero_iff W W.injective]
  exact ⟨key, fun h ↦ by rw [HasConformalWeight, HasConformalWeight, hset]⟩

/-- Let `(π, V)` and `(π, V')` be irreducible Möbius covariant sectors with positive energy of a
local Möbius-covariant net, with the same observables `π`. Then `V = V'`.
`module: mobius-sector-unique.unique` -/
theorem unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V V' : mobiusCover →* unitary (K →L[ℂ] K)}
    (hV : A.IsMobiusSector π V) (hV' : A.IsMobiusSector π V') : V = V' :=
  MonoidHom.ext fun g ↦ Subtype.ext <| ContinuousLinearMap.ext <|
    (hV.map_apply hV' (.refl ℂ K) fun _ _ _ _ ↦ rfl).1 g

/-- Let `(π, V)` be an irreducible Möbius covariant sector with positive energy of a local
Möbius-covariant net. Let `U x`, `x ∈ ℝ`, be a strongly continuous one-parameter group of unitaries
that implements the rotations of the net on the observables `π`. Then there is exactly one real
number `c` such that `U x = exp (2πicx) V (rot x)` for all `x`.
`module: mobius-sector-unique.phase` -/
theorem exists_eq_exp_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    (hV : A.IsMobiusSector π V) {U : ℝ → unitary (K →L[ℂ] K)}
    (hU : ∀ x y, U (x + y) = U x * U y) (hUc : ∀ ξ : K, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ)
    (hUπ : ∀ (x : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
      (U x : K →L[ℂ] K) * π I a * star (U x : K →L[ℂ] K) =
        π (mobiusRot (2 * Real.pi * x) • I) ((A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H) * a *
          star (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H))) :
    ∃! c : ℝ, ∀ x : ℝ, (U x : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * c * x * Complex.I) • (V (rot x) : K →L[ℂ] K) := by
  have := hV.nontrivial
  obtain ⟨ξ, hξ⟩ := exists_norm_eq K zero_le_one
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by simp [hξ])
  have hnorm (u : unitary (K →L[ℂ] K)) (ζ : K) : ‖(u : K →L[ℂ] K) ζ‖ = ‖ζ‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary u.2 ζ
  choose ω hω using fun x ↦ Implements.exists_smul hV.irreducible (.refl ℂ K)
    (fun _ _ _ _ ↦ rfl) (hUπ x)
    (by simpa only [Implements, toMobius_rot] using hV.covariant (rot x))
  replace hω (x : ℝ) (ζ : K) : (U x : K →L[ℂ] K) ζ = ω x • (V (rot x) : K →L[ℂ] K) ζ := hω x ζ
  have hinner (x : ℝ) : inner ℂ ((V (rot x) : K →L[ℂ] K) ξ) ((U x : K →L[ℂ] K) ξ) = ω x := by
    rw [hω, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm, hξ]
    simp
  have hadd (x y : ℝ) : ω (x + y) = ω x * ω y := by
    refine smul_left_injective ℂ (apply_ne_zero (V (rot (x + y))) hξ0) ?_
    change ω (x + y) • _ = (ω x * ω y) • _
    rw [← hω, hU, rot_add, map_mul]
    change (U x : K →L[ℂ] K) ((U y : K →L[ℂ] K) ξ) =
      _ • (V (rot x) : K →L[ℂ] K) ((V (rot y) : K →L[ℂ] K) ξ)
    rw [hω y, map_smul, hω x, smul_smul, mul_comm]
  have hω1 (x : ℝ) : ‖ω x‖ = 1 := by
    have h := hnorm (U x) ξ
    rwa [hω, norm_smul, hnorm, hξ, mul_one] at h
  obtain ⟨c, hc⟩ := Complex.exists_eq_exp_of_map_add_eq_mul (ω := ω)
    ((((hV.continuous ξ).comp continuous_rot).inner (hUc ξ)).congr hinner) hadd hω1
  refine ⟨c, fun x ↦ ContinuousLinearMap.ext fun ζ ↦ by rw [hω, hc]; rfl, fun c' hc' ↦ ?_⟩
  have he (x : ℝ) : Complex.exp ((2 * Real.pi * c' * Complex.I) * x) =
      Complex.exp ((2 * Real.pi * c * Complex.I) * x) := by
    have h : Complex.exp (2 * Real.pi * c' * x * Complex.I) • (V (rot x) : K →L[ℂ] K) ξ =
        ω x • (V (rot x) : K →L[ℂ] K) ξ := (congr($(hc' x) ξ)).symm.trans (hω x ξ)
    rw [hc] at h
    convert smul_left_injective ℂ (apply_ne_zero _ hξ0) h using 2 <;> ring
  have hd (z : ℂ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x)) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul z).cexp
  have h := (hd _).unique ((hd _).congr_of_eventuallyEq (.of_forall he))
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact_mod_cast mul_left_cancel₀ hpi (mul_right_cancel₀ Complex.I_ne_zero h)

end LocalMobiusNet.IsMobiusSector

end CftAnyons
