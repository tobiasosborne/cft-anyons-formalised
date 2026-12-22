/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.MovingSector
import CftAnyons.Defs.WindowPlacement
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.Results.Nets.ChargeGates
import CftAnyons.Results.Nets.WindowLifts

/-! # An operator on a run of bins from the code of the cuts to the code of a sector

The gates of the cuts carry a unitary in slot `0` to a unitary near slot `0` that depends only on
the cuts there. If a run of bins shows these cuts whenever a cutoff of the position of the cut `0`
does not vanish, then the unitaries times the cutoff come from one operator on the run. It takes the
moving vacuum of a configuration to the moving sector, up to an operator `Y w` that depends only on
the position `w` of the cut `0`. -/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons.MovingSectorData

open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {D : MovingVacuumData A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π)

/-- Let the reference isometry of the sector be that of the vacuum with a unitary `u` in slot `0`,
up to the maps `Y w` and the rotations. Let `φ` be a cutoff on the circle and `S` a set of bins that
contains the places of the `6 * 2 ^ k` cuts on each side of the cut `0` for every allowed
configuration with the cut `0` in the support of `φ`. Then a contraction supported on `S` takes the
fibres of the moving vacuum to those of the moving sector, times the cutoff.
Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem exists_exterior_operator {u : unitary (H →L[ℂ] H)} {Y : UnitAddCircle → H → K}
    (hY : ∀ w ζ, E.J ((E.rot (-w) : K →L[ℂ] K) (Y w ζ)) =
      place 0 (u : H →L[ℂ] H) (D.J ((D.rotation.onCircle (-w) : H →L[ℂ] H) ζ)))
    (k : ℕ) {n g : ℕ} [NeZero n] {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {φ : UnitAddCircle → ℝ} (h₀ : ∀ w, 0 ≤ φ w) (h₁ : ∀ w, φ w ≤ 1) {S : Set (ZMod n)}
    (hS : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → φ (gridPoint (x 0)) ≠ 0 →
      ∀ l : Fin (cutCount D.m k), l.val < 6 * 2 ^ k ∨ cutCount D.m k ≤ l.val + 6 * 2 ^ k →
        (x l).1 ∈ S) :
    ∃ O : 𝒟 →L[ℂ] 𝒟, ‖O‖ ≤ 1 ∧ IsBinSupportedOn B S O ∧
      ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → ∀ ζ,
          O (movingFibre D.rotation.onCircle b B x (D.movingVacuum k (fun i ↦ gridPoint (x i)) ζ)) =
            (φ (gridPoint (x 0)) : ℂ) • movingFibre D.rotation.onCircle b B x
              (E.movingSector k (fun i ↦ gridPoint (x i)) (Y (gridPoint (x 0)) ζ)) := by
  obtain ⟨P, hP, hloc, hdep⟩ := D.exists_charge_gates u k
  -- The space is not zero, so there is a basis letter.
  have hJ : Nonempty J := not_isEmpty_iff.1 fun _ ↦ by
    have hΩ := (b.hasSum_repr A.vacuum).unique hasSum_empty
    simpa [hΩ] using A.vacuum_norm
  let good : Set (Fin (cutCount D.m k) → ZMod n × Fin g) :=
    {x | cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0}
  let U (x : Fin (cutCount D.m k) → ZMod n × Fin g) :=
    placeAll fun l ↦ (D.rotation.onCircle (-gridPoint (x l))).val
  have hU (x) : U x ∈ unitary _ := placeAll_mem_unitary fun l ↦ (D.rotation.onCircle _).2
  let M (x : Fin (cutCount D.m k) → ZMod n × Fin g) :=
    (φ (gridPoint (x 0)) : ℂ) • (U x * (P fun i ↦ gridPoint (x i)).val * star (U x))
  have hnorm (x) : ‖M x‖ ≤ 1 := by
    have h := norm_le_one_of_mem_unitary
      (mul_mem (mul_mem (hU x) (P fun i ↦ gridPoint (x i)).2) (Unitary.star_mem (hU x)))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h₀ _)]
    exact (mul_le_of_le_one_right (h₀ _) h).trans (h₁ _)
  -- `M x` acts only on the slots of the labels that `x` has in `S`.
  have hcomm (x) (hx : x ∈ good) (l) (hl : (x l).1 ∉ S) (v : H →L[ℂ] H) :
      Commute (M x) (place l v) := by
    by_cases hφ : φ (gridPoint (x 0)) = 0
    · simp only [M, hφ, Complex.ofReal_zero, zero_smul]
      exact Commute.zero_left _
    · have hn := not_or.1 fun h ↦ hl (hS x hx hφ l h)
      exact (commute_conj_placeAll (fun l ↦ D.rotation.onCircle (-gridPoint (x l)))
        (hloc _ l (not_lt.1 hn.1) (not_le.1 hn.2)) v).smul_left _
  -- `M x` depends only on what `x` shows in `S`.
  have hsame (x) (hx : x ∈ good) (x') (hm : placeMask S x = placeMask S x')
      (hφ : φ (gridPoint (x 0)) ≠ 0) : M x = M x' := by
    have e (l) (hl) : x' l = x l := eq_of_placeMask_eq hm (hS x hx hφ l hl)
    have hPx : (P fun i ↦ gridPoint (x i)) = P fun i ↦ gridPoint (x' i) :=
      hdep _ _ fun l hl ↦ by rw [e l hl]
    simp only [M]
    rw [e 0 (Or.inl (by simp)), ← hPx]
    refine congrArg _ (conj_placeAll_congr (fun l ↦ D.rotation.onCircle (-gridPoint (x l)))
      (fun l ↦ D.rotation.onCircle (-gridPoint (x' l))) fun l hl v ↦ ?_)
    have hn := not_or.1 fun h ↦ hl (by rw [e l h])
    exact hloc _ l (not_lt.1 hn.1) (not_le.1 hn.2) v
  have hcongr (x) (hx : x ∈ good) (x') (hx' : x' ∈ good) (hm : placeMask S x = placeMask S x') :
      M x = M x' := by
    by_cases hφ : φ (gridPoint (x 0)) = 0
    · by_cases hφ' : φ (gridPoint (x' 0)) = 0
      · simp only [M, hφ, hφ', Complex.ofReal_zero, zero_smul]
      · exact (hsame x' hx' x hm.symm hφ').symm
    · exact hsame x hx x' hm hφ
  -- The operators and their adjoints are indexed by two elements that the star exchanges.
  let _ : Star Bool := ⟨not⟩
  obtain ⟨Λ, hΛ⟩ := exists_window_lifts S b B (X := Bool) (ν := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    good (P := fun x c ↦ cond c (M x) (star (M x)))
    (fun x _ c ↦ by cases c <;> simp [hnorm x])
    (fun x _ c ↦ by cases c <;> [exact star_star (M x); rfl])
    (fun x hx c l hl v ↦ by
      cases c
      · have := (hcomm x hx l hl (star v)).star_star
        rwa [← map_star, star_star] at this
      · exact hcomm x hx l hl v)
    (fun x hx x' hx' hm c ↦ by cases c <;> simp [hcongr x hx x' hx' hm])
  refine ⟨Λ true, (hΛ true).2.1, (hΛ true).1, fun x hx ζ ↦ ?_⟩
  have h (ζ') : Λ true (movingFibre D.rotation.onCircle b B x ζ') =
      (φ (gridPoint (x 0)) : ℂ) • movingFibre D.rotation.onCircle b B x
        ((P fun i ↦ gridPoint (x i)).val ζ') := by
    have hUU : star (U x) (U x ζ') = ζ' :=
      congrArg (· ζ') (Unitary.star_mul_self_of_mem (hU x))
    refine (congrArg (· (U x ζ')) ((hΛ true).2.2.2 x hx)).trans ?_
    change wordFibre b B x ((φ (gridPoint (x 0)) : ℂ) •
      U x ((P fun i ↦ gridPoint (x i)).val (star (U x) (U x ζ')))) = _
    rw [hUU, map_smul]
    rfl
  rw [h, D.movingVacuum_eq_cutGates, hP, ← hY]
  rfl

end CftAnyons.MovingSectorData
