/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.UnitaryConjConvergence
import CftAnyons.Results.Nets.CircleDilations
import CftAnyons.Results.Nets.PointDilation.Dilation
import CftAnyons.Results.Nets.PointDilation.Scaling
import CftAnyons.Results.Nets.PointDilation.Translations
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Dilations and translations near one point of the circle

For `a < d < 0` a diffeomorphism that is the identity on `(a, d)` and the dilation by `1 / 2` on
the positive half-line and near its two ends, and diffeomorphisms that translate the point `0` and
move nothing far away from it. The statement speaks of their implementers in a diffeomorphism
covariant net only.

The diffeomorphisms are given by their lifts in turns, where the real point `x` has the turn
`arctan x / π`. The implementers are determined up to phases, so conjugation with them is an action
of the group of lifts on the bounded operators. All relations are proved for this action. -/

@[expose] public section

open Filter Set Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Turns of real points -/

/-- The turn of a real point. -/
private theorem circleTurnPoint_arctan (x : ℝ) :
    circleTurnPoint (Real.arctan x / Real.pi) = (x : OnePoint ℝ) := by
  have hπ := Real.pi_pos
  have h₁ : -(1 / 2) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀ hπ]; linarith [Real.neg_pi_div_two_lt_arctan x]
  have h₂ : Real.arctan x / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hπ]; linarith [Real.arctan_lt_pi_div_two x]
  rw [circleTurnPoint_eq_tan (k := 0) (by simpa using h₁) (by simpa using h₂), Int.cast_zero,
    sub_zero, mul_div_cancel₀ _ hπ.ne', Real.tan_arctan]

private theorem turn_mem (x : ℝ) : Real.arctan x / Real.pi ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan x]
  · rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two x]

private theorem turn_lt {x y : ℝ} : Real.arctan x / Real.pi < Real.arctan y / Real.pi ↔ x < y :=
  (div_lt_div_iff_of_pos_right Real.pi_pos).trans Real.arctan_lt_arctan_iff

private theorem exists_turn {τ : ℝ} (h : τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ x, Real.arctan x / Real.pi = τ :=
  ⟨Real.tan (Real.pi * τ), by
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos, h.1]) (by nlinarith [Real.pi_pos, h.2]),
      mul_div_cancel_left₀ _ Real.pi_pos.ne']⟩

private theorem turn_lt_add_one (x y : ℝ) :
    Real.arctan y / Real.pi < Real.arctan x / Real.pi + 1 := by
  linarith [(turn_mem x).1, (turn_mem y).2]

/-- A bounded interval in turns. -/
private theorem ofIoo_eq_ofTurnIoo {x y : ℝ} (h : x < y) :
    ProperArc.ofIoo x y h = ProperArc.ofTurnIoo (Real.arctan x / Real.pi) (Real.arctan y / Real.pi)
      (turn_lt.2 h) (turn_lt_add_one x y) := by
  refine ProperArc.ext (Subset.antisymm ?_ ?_)
  · rw [ProperArc.coe_ofIoo, ProperArc.coe_ofTurnIoo]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨turn_lt.2 hz.1, turn_lt.2 hz.2⟩, circleTurnPoint_arctan z⟩
  · rw [ProperArc.coe_ofIoo, ProperArc.coe_ofTurnIoo]
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨z, rfl⟩ := exists_turn ⟨(turn_mem x).1.trans hτ.1, hτ.2.trans (turn_mem y).2⟩
    exact ⟨z, ⟨turn_lt.1 hτ.1, turn_lt.1 hτ.2⟩, (circleTurnPoint_arctan z).symm⟩

/-- The arc from infinity to `a` in turns. -/
private theorem compl_translate_eq_ofTurnIoo (a : ℝ) :
    (mobiusTranslate a • ProperArc.positiveHalfLine).compl =
      ProperArc.ofTurnIoo (1 / 2) (Real.arctan a / Real.pi + 1) (by linarith [(turn_mem a).1])
        (by linarith [(turn_mem a).2]) := by
  have h : mobiusTranslate a • ProperArc.positiveHalfLine =
      ProperArc.ofTurnIoo (Real.arctan a / Real.pi) (1 / 2) (turn_mem a).2
        (by linarith [(turn_mem a).1]) := by
    refine ProperArc.ext (Subset.antisymm ?_ ?_)
    · rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, ProperArc.coe_ofTurnIoo]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨_, ⟨turn_lt.2 (?_ : a < z + a), (turn_mem _).2⟩, ?_⟩
      · linarith [mem_Ioi.1 hz]
      · exact (circleTurnPoint_arctan _).trans (mobiusTranslate_smul_coe a z).symm
    · rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, ProperArc.coe_ofTurnIoo]
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨z, rfl⟩ := exists_turn ⟨(turn_mem a).1.trans hτ.1, hτ.2⟩
      refine ⟨_, ⟨z - a, sub_pos.2 (turn_lt.1 hτ.1), rfl⟩, ?_⟩
      exact (mobiusTranslate_smul_coe a (z - a)).trans
        ((congrArg _ (sub_add_cancel z a)).trans (circleTurnPoint_arctan z).symm)
  rw [h, ProperArc.compl_ofTurnIoo]

/-! ### The group of lifts -/

/-- The projection of the group of lifts to the diffeomorphisms of the circle. -/
private theorem exists_projection : ∃ D : DiffeoLift →* circleDiffeoGroup,
    ∀ φ t, (D φ).val (circleTurnPoint t) = circleTurnPoint (φ.val t) := by
  choose D hD using fun φ : DiffeoLift ↦
    exists_circleDiffeo_of_deriv_pos φ.contDiff φ.add_one φ.deriv_pos
  refine ⟨MonoidHom.mk' D fun φ ψ ↦ Subtype.ext (Homeomorph.ext fun p ↦ ?_), hD⟩
  obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
  change (D (φ * ψ)).val _ = (D φ).val ((D ψ).val _)
  rw [hD, hD, hD, DiffeoLift.mul_apply]

/-- A diffeomorphism whose lift is the identity on `[b', a' + 1]` moves only points over
`[a', b']`. -/
private theorem closure_moved_subset {g : circleDiffeoGroup} {φ : ℝ → ℝ}
    (hg : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ t)) {a' b' : ℝ}
    (hφ : ∀ t ∈ Icc b' (a' + 1), φ t = t) :
    closure {p | g.val p ≠ p} ⊆ circleTurnPoint '' Icc a' b' := by
  refine closure_minimal (fun p hp ↦ ?_)
    (isCompact_Icc.image continuous_circleTurnPoint).isClosed
  obtain ⟨s, rfl⟩ := circleTurnPoint_surjective p
  obtain ⟨t, ht, hst⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos s a'
  rw [hst] at hp ⊢
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra! hlt
  exact hp (by rw [hg, hφ t ⟨hlt.le, ht.2.le⟩])

/-- The dilation by `1/2` has a lift that fixes `0` and the turn `1/2` of infinity. -/
private theorem exists_lift_dilate {g : circleDiffeoGroup}
    (hg : ∀ p, g.val p = mobiusDilate (-Real.log 2) • p) :
    ∃ f : DiffeoLift, (∀ t, g.val (circleTurnPoint t) = circleTurnPoint (f.val t)) ∧
      f.val (1 / 2) = 1 / 2 ∧
      ∀ x : ℝ, f.val (Real.arctan x / Real.pi) = Real.arctan (x / 2) / Real.pi := by
  have hx (x : ℝ) : g.val (circleTurnPoint (Real.arctan x / Real.pi)) =
      circleTurnPoint (Real.arctan (x / 2) / Real.pi) := by
    rw [circleTurnPoint_arctan, circleTurnPoint_arctan, hg, mobiusDilate_smul_coe, Real.exp_neg,
      Real.exp_log two_pos, inv_mul_eq_div]
  have hhalf : circleTurnPoint (1 / 2) = OnePoint.infty := by
    simpa using circleTurnPoint_half 0
  obtain ⟨φ, hφ⟩ := exists_diffeoLift g
  obtain ⟨n, hn⟩ : ∃ n : ℤ, φ.val 0 = 0 + n := exists_int_of_circleTurnPoint_eq (by
    have := hx 0
    rwa [Real.arctan_zero, zero_div, zero_div, Real.arctan_zero, zero_div, hφ] at this)
  let f : DiffeoLift := DiffeoLift.translation (-n) * φ
  have hf (t : ℝ) : f.val t = φ.val t - n := by
    simp [f, sub_eq_add_neg]
  have hgf (t : ℝ) : g.val (circleTurnPoint t) = circleTurnPoint (f.val t) := by
    rw [hφ, ← circleTurnPoint_add_int (f.val t) n, hf, sub_add_cancel]
  have hf0 : f.val 0 = 0 := by rw [hf, hn]; ring
  have hint {k : ℤ} (h₁ : (-1 : ℝ) < k) (h₂ : (k : ℝ) < 1) : (k : ℝ) = 0 := by
    have h₁' : -1 < k := by exact_mod_cast h₁
    have h₂' : k < 1 := by exact_mod_cast h₂
    exact_mod_cast (by omega : k = 0)
  have hfh : f.val (1 / 2) = 1 / 2 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, f.val (1 / 2) = 1 / 2 + k := exists_int_of_circleTurnPoint_eq (by
      rw [← hgf, hhalf, hg, mobiusDilate_smul_infty])
    have h₁ := f.strictMono (by norm_num : (0 : ℝ) < 1 / 2)
    have h₂ := f.strictMono (by norm_num : (1 / 2 : ℝ) < 0 + 1)
    rw [f.add_one] at h₂
    rw [hk, hint (by linarith) (by linarith), add_zero]
  refine ⟨f, hgf, hfh, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_eq ((hgf _).symm.trans (hx x))
  have h₁ := f.strictMono (turn_mem x).2
  have h₂ := f.strictMono (by linarith [(turn_mem x).1] : 1 / 2 < Real.arctan x / Real.pi + 1)
  rw [f.add_one] at h₂
  have h₃ := turn_mem (x / 2)
  rw [hk, hint (by linarith [h₃.1, h₃.2]) (by linarith [h₃.1, h₃.2]), add_zero]

/-! ### Conjugation -/

private theorem coe_mul_star (u : unitary (H →L[ℂ] H)) :
    (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self u

/-- Projective implementers act by conjugation. -/
private theorem exists_conj_hom {A : CircleNet H} {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) (D : DiffeoLift →* circleDiffeoGroup) :
    ∃ Γ : DiffeoLift →* ((H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)), ∀ φ x, Γ φ x =
      (U (D φ) : H →L[ℂ] H) * x * star (U (D φ) : H →L[ℂ] H) := by
  refine ⟨MonoidHom.mk' (fun φ ↦ Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (U (D φ))) fun φ ψ ↦ ?_,
    fun φ x ↦ Unitary.conjStarAlgAut_apply _ _⟩
  obtain ⟨z, hz, h⟩ := hU.projective_mul (D φ) (D ψ)
  rw [← map_mul (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H))]
  ext1 x
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, map_mul, Submonoid.coe_mul, h]
  exact (ContinuousLinearMap.smul_mul_star_smul hz _ x).symm

/-- Conjugation with the implementers of a smooth family that starts at the identity converges to
the identity. -/
private theorem tendsto_conj_family {A : CircleNet H} {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) (hUc : IsProjectivelyContinuous U)
    {D : DiffeoLift →* circleDiffeoGroup}
    (hD : ∀ φ t, (D φ).val (circleTurnPoint t) = circleTurnPoint (φ.val t)) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2)) {r : ℝ} (hr : 0 < r) {N : ℝ → DiffeoLift}
    (hN : ∀ t ∈ Ico 0 r, ⇑(N t).val = F t) (hF0 : ∀ τ, F 0 τ = τ) (x : H →L[ℂ] H) (ξ : H) :
    Tendsto (fun t ↦ ((U (D (N t)) : H →L[ℂ] H) * x * star (U (D (N t)) : H →L[ℂ] H)) ξ) (𝓝[>] 0)
      (𝓝 (x ξ)) := by
  obtain ⟨Γ, hΓ⟩ := exists_conj_hom hU D
  have h0 : N 0 = 1 := Subtype.ext (Homeomorph.ext fun τ ↦ by
    rw [hN 0 ⟨le_rfl, hr⟩, hF0]
    rfl)
  have hx : (U (D (N 0)) : H →L[ℂ] H) * x * star (U (D (N 0)) : H →L[ℂ] H) = x := by
    rw [← hΓ, h0, map_one, StarAlgEquiv.one_apply]
  nth_rw 2 [← hx]
  refine Unitary.tendsto_conj_apply (fun ξ η ↦ ?_) x ξ
  have h := hUc 1 {s | s 0 ∈ Ico 0 r} (fun s ↦ F (s 0)) (fun s ↦ D (N (s.val 0)))
    (fun s _ t ↦ (hF.comp (f := fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1 0, p.2)) (by fun_prop)).contDiffAt)
    (fun s t ↦ by rw [hD, hN _ s.2]) ξ η
  have h' : ContinuousOn (fun s : Fin 1 → ℝ ↦ ‖inner ℂ η ((U (D (N (s 0))) : H →L[ℂ] H) ξ)‖)
      {s | s 0 ∈ Ico 0 r} := continuousOn_iff_continuous_domRestrict.2 h
  have h'' : ContinuousOn (fun t ↦ ‖inner ℂ η ((U (D (N t)) : H →L[ℂ] H) ξ)‖) (Ico 0 r) :=
    h'.comp (f := fun t _ ↦ t) (by fun_prop) fun t ht ↦ ht
  exact (h'' 0 ⟨le_rfl, hr⟩).mono_left (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hr))

/-- The inverse of a conjugation. -/
private theorem conj_star_image {u : unitary (H →L[ℂ] H)} {S S' : Set (H →L[ℂ] H)}
    (h : (fun x ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) '' S = S') :
    (fun x ↦ star (u : H →L[ℂ] H) * x * (u : H →L[ℂ] H)) '' S' = S := by
  rw [← h, image_image]
  refine (image_congr fun x _ ↦ ?_).trans (image_id S)
  have hu : star (u : H →L[ℂ] H) * u = 1 := Unitary.coe_star_mul_self u
  calc star (u : H →L[ℂ] H) * (u * x * star (u : H →L[ℂ] H)) * u
      = (star (u : H →L[ℂ] H) * u) * x * (star (u : H →L[ℂ] H) * u) := by simp only [mul_assoc]
    _ = x := by rw [hu, one_mul, mul_one]

/-- An implementer of a lift maps the algebra of an arc to that of the arc with the new ends. -/
private theorem conj_image_eq {A : LocalMobiusNet H} {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A.toCircleNet circleDiffeoGroup U) {g : circleDiffeoGroup}
    {φ : DiffeoLift} (hg : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t))
    {σ τ σ' τ' : ℝ} (hσ : φ.val σ = σ') (hτ : φ.val τ = τ') (h : σ < τ) (h₁ : τ < σ + 1)
    (h' : σ' < τ') (h₁' : τ' < σ' + 1) :
    (fun x : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * x * star (U g : H →L[ℂ] H)) ''
      (A.algebras (.ofTurnIoo σ τ h h₁) : Set (H →L[ℂ] H)) =
        A.algebras (.ofTurnIoo σ' τ' h' h₁') := by
  subst hσ hτ
  rw [← ProperArc.map_ofTurnIoo g.val φ.strictMono φ.contDiff.continuous hg h h₁ h₁']
  exact hU.covariant g _

/-- Implementers of a dilation at the point `0` and of small translations of this point.
`module: point-dilation.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.exists_point_dilation {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) {a d : ℝ} (had : a < d) (hd : d < 0) :
    ∃ (B : unitary (H →L[ℂ] H)) (T : ℝ → unitary (H →L[ℂ] H)) (r : ℝ), 0 < r ∧
      -- `B` commutes with the algebra of `(a, d)` and is the dilation on the positive half-line
      (B : H →L[ℂ] H) ∈ (A.algebras (.ofIoo a d had)).commutant ∧
      (∀ v ∈ A.algebras .positiveHalfLine, (B : H →L[ℂ] H) * v * star (B : H →L[ℂ] H) =
        (A.U (mobiusDilate (-Real.log 2)) : H →L[ℂ] H) * v *
          star (A.U (mobiusDilate (-Real.log 2)) : H →L[ℂ] H)) ∧
      -- `B` preserves `(d, 0)`, the arc from `0` through infinity to `a`, and `(-∞, a)`
      (∀ K ∈ ({.ofIoo d 0 hd, (ProperArc.ofIoo a 0 (had.trans hd)).compl,
          (mobiusTranslate a • ProperArc.positiveHalfLine).compl} : Set ProperArc),
        (fun x : H →L[ℂ] H ↦ (B : H →L[ℂ] H) * x * star (B : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K) ∧
      -- its inverse stretches `(d, t)`
      (∀ (t : ℝ) (ht : 0 < t),
        (fun x : H →L[ℂ] H ↦ star (B : H →L[ℂ] H) * x * (B : H →L[ℂ] H)) ''
          (A.algebras (.ofIoo d t (hd.trans ht)) : Set (H →L[ℂ] H)) =
            A.algebras (.ofIoo d (2 * t) (by linarith))) ∧
      -- `T t` moves the point `0` to `t` and keeps `a` and `d`
      (∀ (t : ℝ) (ht : 0 < t), t < r →
        (fun x : H →L[ℂ] H ↦ (T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ''
          (A.algebras (.ofIoo d 0 hd) : Set (H →L[ℂ] H)) =
            A.algebras (.ofIoo d t (hd.trans ht)) ∧
        (fun x : H →L[ℂ] H ↦ (T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ''
          (A.algebras (ProperArc.ofIoo a 0 (had.trans hd)).compl : Set (H →L[ℂ] H)) =
            A.algebras (ProperArc.ofIoo a t (by linarith)).compl) ∧
      -- the scaling relation, on operators that commute with the algebras of both sides of `0`
      (∀ t : ℝ, 0 < t → t < r → ∀ k : ℕ,
        ∀ x ∈ (A.algebras (.ofIoo d 0 hd)).commutant,
        x ∈ (A.algebras (ProperArc.ofIoo a 0 (had.trans hd)).compl).commutant →
          (B : H →L[ℂ] H) ^ k * ((T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) *
              star (B : H →L[ℂ] H) ^ k =
            (T (t / 2 ^ k) : H →L[ℂ] H) *
              ((B : H →L[ℂ] H) ^ k * x * star (B : H →L[ℂ] H) ^ k) *
              star (T (t / 2 ^ k) : H →L[ℂ] H)) ∧
      -- the translations are strongly continuous at `0` on operators
      ∀ (x : H →L[ℂ] H) (ξ : H), Tendsto
        (fun t ↦ ((T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ξ) (𝓝[>] 0) (𝓝 (x ξ)) := by
  have hπ := Real.pi_pos
  obtain ⟨U, hU, hUc, hUfix, hUm⟩ := hA
  obtain ⟨D, hD⟩ := exists_projection
  obtain ⟨Γ, hΓ⟩ := exists_conj_hom hU D
  obtain ⟨g, hg, z, hz, hgz⟩ := hUm (mobiusDilate (-Real.log 2))
  obtain ⟨f, hgf, hfh, hfx⟩ := exists_lift_dilate hg
  have hDf : D f = g := Subtype.ext (Homeomorph.ext fun p ↦ by
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
    rw [hD, hgf])
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Real.arctan a / Real.pi := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = Real.arctan d / Real.pi := ⟨_, rfl⟩
  have ha' : -(1 / 2) < a₀ := ha₀ ▸ (turn_mem a).1
  have had' : a₀ < d₀ := ha₀ ▸ hd₀ ▸ turn_lt.2 had
  have h0 : Real.arctan 0 / Real.pi = 0 := by rw [Real.arctan_zero, zero_div]
  have hd' : d₀ < 0 := by rw [← h0, hd₀]; exact turn_lt.2 hd
  obtain ⟨φ, ε, hε, hφ, hφ'⟩ := exists_dilation_lift hfh hfx ha' had' hd'
  have hφx (x : ℝ) (hx : -ε ≤ Real.arctan x / Real.pi) :
      φ.val (Real.arctan x / Real.pi) = Real.arctan (x / 2) / Real.pi := by
    rw [hφ _ ⟨hx, (turn_mem x).2.le⟩, hfx]
  have hφa : φ.val (a₀ + 1) = a₀ + 1 := by
    rw [φ.add_one, hφ' a₀ ⟨by linarith, by linarith⟩]
  have hφd : φ.val d₀ = d₀ := hφ' d₀ ⟨by linarith, by linarith⟩
  have hφ0 : φ.val 0 = 0 := by simpa using hφx 0 (by rw [h0]; linarith)
  have hφh : φ.val (1 / 2) = 1 / 2 := by rw [hφ _ ⟨by linarith, le_rfl⟩, hfh]
  obtain ⟨w, r, F, hw, hwd, hr, hF, hFN, hF0, hFx, hFid⟩ :=
    exists_translation_lifts (ha'.trans had') hd'
  have : Nonempty DiffeoLift := ⟨1⟩
  choose! N hN using hFN
  have hNx {t : ℝ} (ht : t ∈ Ico 0 r) (x : ℝ) (hx : |Real.arctan x / Real.pi| ≤ w / 2) :
      (N t).val (Real.arctan x / Real.pi) = Real.arctan (x + t) / Real.pi := by
    rw [hN t ht, hFx t x hx]
  have hNid {t : ℝ} (ht : t ∈ Ico 0 r) (τ : ℝ) (hτ : τ ∈ Icc (w - 1) (-w)) :
      (N t).val τ = τ := by rw [hN t ht, hFid t τ hτ]
  have hNd {t : ℝ} (ht : t ∈ Ico 0 r) : (N t).val d₀ = d₀ :=
    hNid ht _ ⟨by linarith, by linarith⟩
  have hNa {t : ℝ} (ht : t ∈ Ico 0 r) : (N t).val (a₀ + 1) = a₀ + 1 := by
    rw [DiffeoLift.add_one, hNid ht _ ⟨by linarith, by linarith⟩]
  have hN0 {t : ℝ} (ht : t ∈ Ico 0 r) :
      (N t).val (Real.arctan 0 / Real.pi) = Real.arctan t / Real.pi := by
    rw [hNx ht 0 (by rw [h0, abs_zero]; linarith), zero_add]
  have hΓfix (χ : DiffeoLift) {y : H →L[ℂ] H}
      (hy : (U (D χ) : H →L[ℂ] H) * y = y * (U (D χ) : H →L[ℂ] H)) : Γ χ y = y := by
    rw [hΓ, hy, mul_assoc, coe_mul_star, mul_one]
  -- the arcs in turns
  have hL {t : ℝ} (ht : 0 ≤ t) : ProperArc.ofIoo d t (hd.trans_le ht) =
      .ofTurnIoo d₀ (Real.arctan t / Real.pi)
        (hd₀ ▸ turn_lt.2 (hd.trans_le ht)) (hd₀ ▸ turn_lt_add_one d t) := by
    subst hd₀
    exact ofIoo_eq_ofTurnIoo _
  have hR {t : ℝ} (ht : 0 ≤ t) : (ProperArc.ofIoo a t ((had.trans hd).trans_le ht)).compl =
      .ofTurnIoo (Real.arctan t / Real.pi) (a₀ + 1) (ha₀ ▸ turn_lt_add_one a t)
        (by linarith [ha₀ ▸ turn_lt.2 ((had.trans hd).trans_le ht)]) := by
    subst ha₀
    rw [ofIoo_eq_ofTurnIoo, ProperArc.compl_ofTurnIoo]
  refine ⟨U (D φ), fun t ↦ U (D (N t)), r, hr, ?_, fun v hv ↦ ?_, ?_, fun t ht ↦ ?_,
    fun t ht htr ↦ ⟨?_, ?_⟩, fun t ht htr k x hx₁ hx₂ ↦ ?_, fun x ξ ↦ ?_⟩
  · refine hUfix _ _ fun p hp ↦ ?_
    rw [ProperArc.coe_ofIoo] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have h₁ : a₀ < Real.arctan x / Real.pi := ha₀ ▸ turn_lt.2 hx.1
    have h₂ : Real.arctan x / Real.pi < d₀ := hd₀ ▸ turn_lt.2 hx.2
    rw [← circleTurnPoint_arctan, hD, hφ' _ ⟨by linarith, by linarith⟩]
  · -- `f⁻¹ φ` fixes the half-line
    have hfix : (U (D (f⁻¹ * φ)) : H →L[ℂ] H) ∈ (A.algebras .positiveHalfLine).commutant := by
      refine hUfix _ _ fun p hp ↦ ?_
      rw [ProperArc.coe_positiveHalfLine] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have hx' : 0 < Real.arctan x / Real.pi := div_pos (Real.arctan_pos.2 hx) hπ
      rw [← circleTurnPoint_arctan, hD, DiffeoLift.mul_apply,
        hφ _ ⟨by linarith, (turn_mem x).2.le⟩]
      exact congrArg _ (f.val.symm_apply_apply _)
    rw [← hΓ, ← mul_inv_cancel_left f φ, map_mul, StarAlgEquiv.mul_apply,
      hΓfix _ (VonNeumannAlgebra.mem_commutant_iff.1 hfix v hv).symm, hΓ, hDf, hgz,
      ContinuousLinearMap.smul_mul_star_smul hz]
  · have h₀ := hL le_rfl
    have h₀' := hR le_rfl
    simp only [h0] at h₀ h₀'
    rintro K (rfl | rfl | rfl)
    · rw [h₀]
      exact conj_image_eq hU (hD φ) hφd hφ0 _ _ _ _
    · rw [h₀']
      exact conj_image_eq hU (hD φ) hφ0 hφa _ _ _ _
    · subst ha₀
      rw [compl_translate_eq_ofTurnIoo]
      exact conj_image_eq hU (hD φ) hφh hφa _ _ _ _
  · have h₁ : 0 < Real.arctan (2 * t) / Real.pi := div_pos (Real.arctan_pos.2 (by linarith)) hπ
    rw [hL ht.le, hL (by linarith : (0 : ℝ) ≤ 2 * t)]
    refine conj_star_image (conj_image_eq hU (hD φ) hφd ?_ _ _ _ _)
    rw [hφx _ (by linarith), mul_div_cancel_left₀ t two_ne_zero]
  · rw [hL le_rfl, hL ht.le]
    exact conj_image_eq hU (hD _) (hNd ⟨ht.le, htr⟩) (hN0 ⟨ht.le, htr⟩) _ _ _ _
  · rw [hR le_rfl, hR ht.le]
    exact conj_image_eq hU (hD _) (hN0 ⟨ht.le, htr⟩) (hNa ⟨ht.le, htr⟩) _ _ _ _
  · have hs : t / 2 ^ k ∈ Ico 0 r :=
      ⟨by positivity, (div_le_self ht.le (one_le_pow₀ one_le_two)).trans_lt htr⟩
    obtain ⟨ζ, χ, χ', hζ, h₁, h₂, he, hχ, hχ'⟩ := exists_scaling_lifts k ha' had' hε hw hwd ht hφx
      hφ' (hNx ⟨ht.le, htr⟩) (hNid ⟨ht.le, htr⟩) (hNx hs) (hNid hs)
    -- the two factors are localised on the two sides of `0`
    have hχx : Γ χ x = x := by
      refine hΓfix χ (VonNeumannAlgebra.mem_commutant_iff.1 hx₁ _ (hU.local_mem _ _ ?_))
      rw [hL le_rfl, ProperArc.coe_ofTurnIoo, h0]
      exact (closure_moved_subset (hD χ) hχ).trans
        (image_mono (Icc_subset_Ioo (by linarith) (by linarith)))
    have hχx' : Γ χ' x = x := by
      refine hΓfix χ' (VonNeumannAlgebra.mem_commutant_iff.1 hx₂ _ (hU.local_mem _ _ ?_))
      rw [hR le_rfl, ProperArc.coe_ofTurnIoo, h0]
      exact (closure_moved_subset (hD χ') hχ').trans
        (image_mono (Icc_subset_Ioo hζ (by linarith)))
    have hpow (y : H →L[ℂ] H) : (U (D φ) : H →L[ℂ] H) ^ k * y * star (U (D φ) : H →L[ℂ] H) ^ k =
        Γ (φ ^ k) y := by
      clear hs he
      induction k generalizing y with
      | zero => simp
      | succ k ih =>
        rw [pow_succ φ, map_mul, StarAlgEquiv.mul_apply, ← ih, hΓ, pow_succ, pow_succ']
        simp only [mul_assoc]
    rw [hpow, hpow, ← hΓ, ← hΓ, ← StarAlgEquiv.mul_apply, ← map_mul, he, map_mul, map_mul, map_mul]
    simp only [StarAlgEquiv.mul_apply, hχx, hχx']
  · exact tendsto_conj_family hU hUc hD hF hr hN hF0 x ξ

end CftAnyons
