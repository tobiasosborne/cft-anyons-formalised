/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.NetDynamics
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CftAnyons.Defs.CellArc
import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.ForMathlib.UpperHalfPlaneUniqueness
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.RotationWeights
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The Reeh–Schlieder property of a local Möbius net

Module `reeh-schlieder`. Let `U` be a strongly continuous unitary representation of the Möbius group
with positive rotation energy. A matrix coefficient of the rotations that vanishes near the angle
`0` vanishes everywhere, because it is the boundary value of a bounded holomorphic function on the
upper half-plane. For a local Möbius net it follows that the vectors orthogonal to `A(I) Ω` do not
depend on the arc `I`. They form a subspace that is invariant under the net and orthogonal to `Ω`,
so it is zero. Hence the vacuum is cyclic and separating for every arc algebra.

## Main results

* `CftAnyons.inner_mobiusRot_eq_zero_of_forall_abs_lt`: the continuation.
* `CftAnyons.LocalMobiusNet.hasCyclicSeparatingVacuum`: the vacuum is cyclic and separating.
* `CftAnyons.LocalMobiusNet.exists_forall_ne_smul_one`: the arc algebras are not the scalars.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace OnePoint

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Continuation

variable {U : PSL →* unitary (H →L[ℂ] H)}

private theorem inner_eq_zero_of_mem_weights {m n : ℤ} (hmn : m ≠ n) {ξ η : H}
    (hξ : ξ ∈ rotationWeightSpace U m) (hη : η ∈ rotationWeightSpace U n) : ⟪ξ, η⟫_ℂ = 0 := by
  have hd : ((n : ℂ) - m) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
  have h := ContinuousLinearMap.inner_map_map_of_mem_unitary
    (U (mobiusRot (Real.pi / (n - m)))).2 ξ η
  rw [mem_rotationWeightSpace.mp hξ, mem_rotationWeightSpace.mp hη, inner_smul_left,
    inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add] at h
  have he : (starRingEnd ℂ) ((m : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I) +
      (n : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_pi_mul_I, neg_one_mul, neg_eq_self] at h
  exact h

private theorem isClosed_rotationWeightSpace (n : ℤ) :
    IsClosed (rotationWeightSpace U n : Set H) := by
  have he : (rotationWeightSpace U n : Set H) = ⋂ θ : ℝ, {ξ : H |
      (U (mobiusRot θ) : H →L[ℂ] H) ξ = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) • ξ} := by
    ext ξ
    simp [mem_rotationWeightSpace]
  rw [he]
  exact isClosed_iInter fun θ ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- Every vector is the sum of its components of nonnegative weight. -/
private theorem exists_hasSum_weights
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (η : H) : ∃ y : ℕ → H, (∀ n : ℕ, y n ∈ rotationWeightSpace U n) ∧ HasSum y η := by
  have hcs (n : ℕ) : CompleteSpace (rotationWeightSpace U n) :=
    (isClosed_rotationWeightSpace (U := U) n).completeSpace_coe
  have ho : OrthogonalFamily ℂ (fun n : ℕ ↦ rotationWeightSpace U n)
      fun n ↦ (rotationWeightSpace U n).subtypeₗᵢ := fun m n hmn v w ↦
    inner_eq_zero_of_mem_weights (by exact_mod_cast hmn) v.2 w.2
  have hs := IsHilbertSum.mkInternal _ ho (topologicalClosure_iSup_rotationWeightSpace hc hU).ge
  refine ⟨fun n ↦ hs.linearIsometryEquiv η n, fun n : ℕ ↦ (hs.linearIsometryEquiv η n).2, ?_⟩
  simpa using hs.hasSum_linearIsometryEquiv_symm (hs.linearIsometryEquiv η)

/-- A matrix coefficient of the rotations that vanishes near the angle `0` vanishes at every angle.
`module: reeh-schlieder.continuation` -/
theorem inner_mobiusRot_eq_zero_of_forall_abs_lt
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    {ξ η : H} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ θ : ℝ, |θ| < ε → inner ℂ ξ ((U (mobiusRot θ) : H →L[ℂ] H) η) = 0) (θ : ℝ) :
    inner ℂ ξ ((U (mobiusRot θ) : H →L[ℂ] H) η) = 0 := by
  obtain ⟨y, hy, hsum⟩ := exists_hasSum_weights hc hU η
  let F : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp (n * z * Complex.I) * ⟪ξ, y n⟫_ℂ
  have hF (θ : ℝ) : HasSum (fun n ↦ F n θ) ⟪ξ, (U (mobiusRot θ) : H →L[ℂ] H) η⟫_ℂ := by
    have h1 := (hsum.mapL (U (mobiusRot θ) : H →L[ℂ] H)).mapL (innerSL ℂ ξ)
    refine h1.congr_fun fun n ↦ ?_
    have h2 := mem_rotationWeightSpace.1 (hy n) θ
    simp only [innerSL_apply_apply, h2, inner_smul_right, F, Int.cast_natCast]
  have hs : Summable fun n ↦ ‖⟪ξ, y n⟫_ℂ‖ := by
    simpa [F] using (hF 0).summable.norm
  have hle (n : ℕ) (z : ℂ) (hz : 0 ≤ z.im) : ‖F n z‖ ≤ ‖⟪ξ, y n⟫_ℂ‖ := by
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    simpa using mul_nonneg n.cast_nonneg hz
  have hz := Complex.eq_zero_of_forall_abs_lt_of_nonneg_im (g := fun z ↦ ∑' n, F n z)
    (continuousOn_tsum (fun n ↦ by fun_prop) hs hle)
    (Complex.differentiableOn_tsum_of_summable_norm hs (fun n ↦ by fun_prop)
      (isOpen_lt continuous_const Complex.continuous_im) fun n z hz ↦ hle n z (le_of_lt hz))
    (fun z hz ↦ tsum_of_norm_bounded hs.hasSum fun n ↦ hle n z hz) hε
    (fun x hx ↦ (hF x).tsum_eq.trans (h x hx)) (z := θ) (by simp)
  exact (hF θ).tsum_eq.symm.trans hz

end Continuation

section Arcs

/-- The complement of a turn arc runs from its end to its start one turn later. -/
private theorem compl_ofTurnIoo {a b : ℝ} (hab : a < b) (hb : b < a + 1) :
    (ProperArc.ofTurnIoo a b hab hb).compl =
      ProperArc.ofTurnIoo b (a + 1) hb (by linarith) := by
  apply ProperArc.ext
  rw [ProperArc.coe_compl, interior_compl, ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
  ext p
  constructor
  · intro hp
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one (α := ℝ)) t a
    rw [zsmul_one] at hn
    refine ⟨t + n, ⟨lt_of_not_ge fun hle ↦ hp ⟨t + n, ⟨hn.1, hle⟩, ?_⟩, hn.2⟩, ?_⟩ <;>
      exact circleTurnPoint_add_int t n
  · rintro ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
    have := circleTurnPoint_injOn_Ico a ⟨hs.1, hs.2.trans_lt hb⟩ ⟨hab.le.trans ht.1.le, ht.2⟩ he
    exact (hs.2.trans_lt ht.1).ne this

/-- The turn arcs that end at infinity are translates of the positive half-line. -/
private theorem exists_smul_positiveHalfLine_eq_ofTurnIoo {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    mobiusTranslate (Real.tan (Real.pi * (1 / 2 - l))) • ProperArc.positiveHalfLine =
      ProperArc.ofTurnIoo (1 / 2 - l) (1 / 2) (by linarith) (by linarith) := by
  have hπ := Real.pi_pos
  apply ProperArc.ext
  rw [coe_mobiusTranslate_smul_positiveHalfLine, ProperArc.coe_ofTurnIoo]
  have htan {t : ℝ} (h1 : -(1 / 2) < t) (h2 : t < 1 / 2) :
      circleTurnPoint t = ((Real.tan (Real.pi * t) : ℝ) : OnePoint ℝ) := by
    simpa using circleTurnPoint_eq_tan (k := 0) (t := t) (by simpa using h1) (by simpa using h2)
  have hl' : -(Real.pi / 2) < Real.pi * (1 / 2 - l) := by nlinarith
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := Real.arctan_lt_pi_div_two x
    have h2 : Real.pi * (1 / 2 - l) < Real.arctan x := by
      rw [← Real.arctan_tan hl' (by nlinarith)]
      exact Real.arctan_strictMono hx
    have h3 : Real.pi * (Real.arctan x / Real.pi) = Real.arctan x := by field_simp
    have h4 : 1 / 2 - l < Real.arctan x / Real.pi := by
      rw [lt_div_iff₀ hπ]
      linarith
    have h5 : Real.arctan x / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    refine ⟨Real.arctan x / Real.pi, ⟨h4, h5⟩, ?_⟩
    rw [htan (by linarith) h5, h3, Real.tan_arctan]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.tan (Real.pi * t), ?_, (htan (by linarith [ht.1]) ht.2).symm⟩
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two hl' (by nlinarith [ht.2])
      (mul_lt_mul_of_pos_left ht.1 hπ)

/-- The Möbius group acts transitively on the arcs. -/
private theorem exists_smul_positiveHalfLine_eq (J : ProperArc) :
    ∃ g : PSL, g • ProperArc.positiveHalfLine = J := by
  obtain ⟨a, b, hab, hb, rfl⟩ := J.exists_eq_ofTurnIoo
  refine ⟨mobiusRot (2 * Real.pi * (b - 1 / 2)) *
    mobiusTranslate (Real.tan (Real.pi * (1 / 2 - (b - a)))), ?_⟩
  rw [mul_smul, exists_smul_positiveHalfLine_eq_ofTurnIoo (by linarith) (by linarith),
    ProperArc.mobiusRot_smul_ofTurnIoo]
  apply ProperArc.ext
  simp only [ProperArc.coe_ofTurnIoo]
  congr 2 <;> ring

/-- A conjugate of the rotation by half a turn takes an arc to its complement. -/
private theorem exists_conj_mobiusRot_smul_eq_compl (J : ProperArc) :
    ∃ g : PSL, (g * mobiusRot Real.pi * g⁻¹) • J = J.compl := by
  obtain ⟨g, rfl⟩ := exists_smul_positiveHalfLine_eq J
  refine ⟨g, ?_⟩
  have hL : ProperArc.positiveHalfLine =
      ProperArc.ofTurnIoo 0 (1 / 2) (by norm_num) (by norm_num) := by
    have h := exists_smul_positiveHalfLine_eq_ofTurnIoo (l := 1 / 2) (by norm_num) (by norm_num)
    simpa only [sub_self, mul_zero, Real.tan_zero, mobiusTranslate_zero, one_smul] using h
  have hR : mobiusRot Real.pi • ProperArc.positiveHalfLine = ProperArc.positiveHalfLine.compl := by
    have h := ProperArc.mobiusRot_smul_ofTurnIoo (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num)
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h
    rw [hL, h, compl_ofTurnIoo]
    apply ProperArc.ext
    simp only [ProperArc.coe_ofTurnIoo]
    norm_num
  rw [mul_smul, inv_smul_smul, mul_smul, hR, mobius_smul_compl]

/-- The arcs around a point whose closure lies in a given neighbourhood. -/
private theorem exists_arc_closure_subset {V : Set (OnePoint ℝ)} (hV : IsOpen V)
    {q : OnePoint ℝ} (hq : q ∈ V) :
    ∃ J : ProperArc, q ∈ J ∧ closure (J : Set (OnePoint ℝ)) ⊆ V := by
  obtain ⟨s, rfl⟩ := circleTurnPoint_surjective q
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage continuous_circleTurnPoint) s hq
  have hm : 0 < min (δ / 2) (1 / 4) := by positivity
  have h1 := min_le_left (δ / 2) (1 / 4 : ℝ)
  have h2 := min_le_right (δ / 2) (1 / 4 : ℝ)
  refine ⟨ProperArc.ofTurnIoo (s - min (δ / 2) (1 / 4)) (s + min (δ / 2) (1 / 4))
    (by linarith) (by linarith), ?_, ?_⟩
  · rw [← SetLike.mem_coe, ProperArc.coe_ofTurnIoo]
    exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
  · rw [ProperArc.closure_ofTurnIoo]
    rintro _ ⟨t, ht, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- An arc has a point different from a given one. -/
private theorem exists_mem_ne (I : ProperArc) (q : OnePoint ℝ) : ∃ p ∈ I, p ≠ q := by
  obtain ⟨a, b, hab, hb, rfl⟩ := I.exists_eq_ofTurnIoo
  by_contra! h
  have h1 := h (circleTurnPoint (a + (b - a) / 3)) ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have h2 := h (circleTurnPoint (a + (b - a) / 2)) ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have := circleTurnPoint_injOn_Ico a ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (h1.trans h2.symm)
  linarith

/-- Small conjugated rotations keep a compactly contained arc inside. -/
private theorem exists_forall_conj_mobiusRot_smul_le {I J : ProperArc}
    (hJI : J.CompactlyInside I) (g : PSL) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (g * mobiusRot t * g⁻¹) • J ≤ I := by
  have h0 : mobiusRot 0 = 1 := by simpa using mobiusRot_add 0 0
  have hcont : Continuous fun z : ℝ × OnePoint ℝ ↦ (g * mobiusRot z.1 * g⁻¹) • z.2 :=
    ((continuous_const.mul (continuous_mobiusRot.comp continuous_fst)).mul
      continuous_const).smul continuous_snd
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ closure (J : Set (OnePoint ℝ)),
      (g * mobiusRot t * g⁻¹) • p ∈ (I : Set (OnePoint ℝ)) := by
    refine isClosed_closure.isCompact.eventually_forall_of_forall_eventually fun p hp ↦ ?_
    refine hcont.continuousAt.eventually_mem (I.isOpen.mem_nhds ?_)
    simpa [h0] using hJI hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [← SetLike.coe_subset_coe, coe_mobius_smul_arc]
  rintro _ ⟨p, hp, rfl⟩
  exact hball (by simpa using ht) p (subset_closure hp)

end Arcs

namespace LocalMobiusNet

variable (A : LocalMobiusNet H)

/-- The vectors orthogonal to `A(I) Ω`. -/
private noncomputable def vacuumNull (I : ProperArc) : Submodule ℂ H :=
  (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))ᗮ

private theorem mem_vacuumNull {I : ProperArc} {ξ : H} :
    ξ ∈ A.vacuumNull I ↔ ∀ a ∈ A.algebras I, ⟪ξ, a A.vacuum⟫_ℂ = 0 := by
  rw [vacuumNull, Submodule.mem_orthogonal']
  refine ⟨fun h a ha ↦ h _ (Submodule.subset_span ⟨a, ha, rfl⟩), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact h a ha
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

private theorem vacuumNull_anti {I K : ProperArc} (h : I ≤ K) :
    A.vacuumNull K ≤ A.vacuumNull I := fun _ hξ ↦
  A.mem_vacuumNull.2 fun a ha ↦ A.mem_vacuumNull.1 hξ a (A.algebras.monotone h ha)

private theorem coe_U_inv (g : PSL) :
    (A.U g⁻¹ : H →L[ℂ] H) = star (A.U g : H →L[ℂ] H) := by
  rw [map_inv]
  exact Unitary.coe_star

private theorem U_mul_apply (g k : PSL) (ξ : H) :
    (A.U (g * k) : H →L[ℂ] H) ξ = (A.U g : H →L[ℂ] H) ((A.U k : H →L[ℂ] H) ξ) := by
  rw [map_mul]
  rfl

/-- The moved algebra acts on the vacuum as the moved operator. -/
private theorem conj_apply_vacuum (k : PSL) (b : H →L[ℂ] H) :
    ((A.U k : H →L[ℂ] H) * b * star (A.U k : H →L[ℂ] H)) A.vacuum =
      (A.U k : H →L[ℂ] H) (b A.vacuum) := by
  rw [← coe_U_inv]
  exact congrArg (fun x ↦ (A.U k : H →L[ℂ] H) (b x)) (A.vacuum_invariant k⁻¹)

private theorem vacuumNull_le_conj_mobiusRot {I J : ProperArc} (hJI : J.CompactlyInside I)
    (g : PSL) (θ : ℝ) :
    A.vacuumNull I ≤ A.vacuumNull ((g * mobiusRot θ * g⁻¹) • J) := by
  intro ξ hξ
  rw [mem_vacuumNull] at hξ ⊢
  have key (b : H →L[ℂ] H) (hb : b ∈ A.algebras J) (t : ℝ) :
      ⟪ξ, (A.U (g * mobiusRot t * g⁻¹) : H →L[ℂ] H) (b A.vacuum)⟫_ℂ =
        ⟪(A.U g⁻¹ : H →L[ℂ] H) ξ,
          (A.U (mobiusRot t) : H →L[ℂ] H) ((A.U g⁻¹ : H →L[ℂ] H) (b A.vacuum))⟫_ℂ := by
    rw [U_mul_apply, U_mul_apply, A.coe_U_inv g, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨ε, hε, hsmall⟩ := exists_forall_conj_mobiusRot_smul_le hJI g
  intro c hc
  set k := g * mobiusRot θ * g⁻¹ with hk
  have hc' : c ∈ (A.algebras (k • J) : Set (H →L[ℂ] H)) := hc
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ A.algebras J,
      (A.U k : H →L[ℂ] H) * b * star (A.U k : H →L[ℂ] H) = c := by
    refine ⟨star (A.U k : H →L[ℂ] H) * c * (A.U k : H →L[ℂ] H), ?_, ?_⟩
    · rw [A.mem_algebras_iff_conj_mem k J]
      convert hc using 1
      have h1 : (A.U k : H →L[ℂ] H) * star (A.U k : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self _
      simp only [mul_assoc, h1, mul_one]
      rw [← mul_assoc, h1, one_mul]
    · have h1 : (A.U k : H →L[ℂ] H) * star (A.U k : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self _
      simp only [mul_assoc, h1, mul_one]
      rw [← mul_assoc, h1, one_mul]
  rw [conj_apply_vacuum, hk, key b hb]
  refine inner_mobiusRot_eq_zero_of_forall_abs_lt A.stronglyContinuous A.positiveEnergy hε
    (fun t ht ↦ ?_) θ
  rw [← key b hb, ← conj_apply_vacuum]
  exact hξ _ (A.algebras.monotone (hsmall t ht) ((A.mem_algebras_iff_conj_mem _ J b).1 hb))

private theorem vacuumNull_le_compl {I J : ProperArc} (hJI : J.CompactlyInside I) :
    A.vacuumNull I ≤ A.vacuumNull J.compl := by
  obtain ⟨g, hg⟩ := exists_conj_mobiusRot_smul_eq_compl J
  exact hg ▸ A.vacuumNull_le_conj_mobiusRot hJI g Real.pi

/-- The null vectors do not depend on the arc. -/
private theorem vacuumNull_le (I K : ProperArc) : A.vacuumNull I ≤ A.vacuumNull K := by
  obtain ⟨q, hq⟩ := K.compl.isConnected.nonempty
  obtain ⟨p, hpI, hpq⟩ := exists_mem_ne I q
  obtain ⟨J, -, hJ⟩ := exists_arc_closure_subset (I.isOpen.inter isOpen_ne) ⟨hpI, hpq⟩
  have hqJ : q ∈ (J.compl : Set (OnePoint ℝ)) := by
    rw [ProperArc.coe_compl, interior_compl]
    exact fun h ↦ (hJ h).2 rfl
  obtain ⟨J', -, hJ'⟩ :=
    exists_arc_closure_subset (J.compl.isOpen.inter K.compl.isOpen) ⟨hqJ, hq⟩
  have hK : K ≤ J'.compl := by
    rw [← SetLike.coe_subset_coe, ProperArc.coe_compl, interior_compl]
    exact fun x hx h ↦ K.disjoint_compl.le_bot ⟨hx, (hJ' h).2⟩
  exact (A.vacuumNull_le_compl fun x hx ↦ (hJ hx).1).trans
    ((A.vacuumNull_le_compl fun x hx ↦ (hJ' hx).1).trans (A.vacuumNull_anti hK))

/-- The null vectors are invariant under the whole net. -/
private theorem apply_mem_vacuumNull {I K : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras K)
    {ξ : H} (hξ : ξ ∈ A.vacuumNull I) : a ξ ∈ A.vacuumNull I := by
  refine A.vacuumNull_le K I (A.mem_vacuumNull.2 fun b hb ↦ ?_)
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact A.mem_vacuumNull.1 (A.vacuumNull_le I K hξ) _ (mul_mem (star_mem ha) hb)

private theorem vacuumNull_eq_bot (I : ProperArc) : A.vacuumNull I = ⊥ := by
  set N := A.vacuumNull I with hN
  have hcl : CompleteSpace N := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hcomm : N.starProjection ∈
      Set.centralizer (⋃ K, (A.algebras K : Set (H →L[ℂ] H))) := by
    intro a ha
    obtain ⟨K, ha⟩ := mem_iUnion.1 ha
    ext x
    refine (Submodule.eq_starProjection_of_mem_orthogonal
      (A.apply_mem_vacuumNull ha (N.starProjection_apply_mem x)) ?_).symm
    rw [ContinuousLinearMap.coe_coe, ← map_sub, Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 (N.sub_starProjection_mem_orthogonal x) _
      (A.apply_mem_vacuumNull (star_mem ha) hu)
  have hΩ : N.starProjection A.vacuum = 0 := by
    refine (N.starProjection_apply_eq_zero_iff).2 ((Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_)
    exact A.mem_vacuumNull.1 hu 1 (one_mem _)
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_
  refine A.vacuum_cyclic.eq_zero_of_inner_right ℂ ?_
  rintro _ ⟨T, hT, rfl⟩
  have h1 : N.starProjection (T A.vacuum) = 0 := by
    have h := congrArg (fun S : H →L[ℂ] H ↦ S A.vacuum) (hT _ hcomm)
    refine h.trans ?_
    change T (N.starProjection A.vacuum) = 0
    rw [hΩ, map_zero]
  exact (Submodule.mem_orthogonal' _ _).1 (N.starProjection_apply_eq_zero_iff.1 h1) ξ hξ

/-- The vectors `a Ω` with `a` in an arc algebra are dense. -/
private theorem dense_algebras_vacuum (I : ProperArc) :
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) := by
  have h : (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T A.vacuum) ''
      (A.algebras I : Set (H →L[ℂ] H)))).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 (A.vacuumNull_eq_bot I)
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2 h).mono fun x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, zero_mem (A.algebras I), rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem (S := VonNeumannAlgebra H) ha hb, rfl⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, (A.algebras I).toStarSubalgebra.smul_mem ha c, rfl⟩

/-- The vacuum of a local Möbius net is cyclic and separating for the algebra of every arc.
`module: reeh-schlieder.cyclic_separating` -/
theorem hasCyclicSeparatingVacuum : A.toCircleNet.HasCyclicSeparatingVacuum := by
  refine fun I ↦ ⟨A.dense_algebras_vacuum I, fun a ha h0 ↦ ?_⟩
  refine ContinuousLinearMap.coeFn_injective
    (Continuous.ext_on (A.dense_algebras_vacuum I.compl) a.continuous continuous_zero ?_)
  rintro _ ⟨b, hb, rfl⟩
  have h := congrArg (fun T : H →L[ℂ] H ↦ T A.vacuum)
    (A.locality I.disjoint_compl a ha b hb)
  refine h.trans ?_
  change b (a A.vacuum) = 0
  rw [show a A.vacuum = 0 from h0, map_zero]

/-- The algebra of an arc of a local Möbius net contains an operator that is not a scalar, unless
the Hilbert space is a line. `module: reeh-schlieder.nonscalar` -/
theorem exists_forall_ne_smul_one (hH : Module.finrank ℂ H ≠ 1) (I : ProperArc) :
    ∃ b ∈ A.algebras I, ∀ z : ℂ, b ≠ z • 1 := by
  by_contra! h
  have hΩ : A.vacuum ≠ 0 := by
    intro h0
    simpa [h0] using A.vacuum_norm
  have hd : Dense (Submodule.span ℂ {A.vacuum} : Set H) := by
    refine (A.dense_algebras_vacuum I).mono ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨z, rfl⟩ := h b hb
    exact Submodule.mem_span_singleton.2 ⟨z, rfl⟩
  refine hH ((finrank_eq_one_iff_of_ne_zero' A.vacuum hΩ).2 fun w ↦ ?_)
  have hw : w ∈ (Submodule.span ℂ {A.vacuum} : Set H) := by
    rw [← (Submodule.isClosed_of_finiteDimensional _).closure_eq, hd.closure_eq]
    exact mem_univ w
  exact Submodule.mem_span_singleton.1 hw

end LocalMobiusNet

end CftAnyons
