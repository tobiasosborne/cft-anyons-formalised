/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.InvariantVectors
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Diffeomorphism covariance of the net of fixed points

Let `U` be projective local implementers of the diffeomorphisms of the circle that commute with the
members of a symmetry group up to phases, `u U(g) = χ(g) U(g) u`. If they are projectively
continuous, all phases are `1`. To see this, join `g` to the identity by the diffeomorphisms `g_s`
with the lifts `(1 - s) t + s f(t)`, where `f` is a lift of `g`. The vectors `U(g_s) Ω` are
eigenvectors of `u` with the eigenvalues `χ(g_s)`. By continuity nearby ones are not orthogonal, so
they have the same eigenvalue. Hence `χ(g_s)` does not depend on `s`, and it is `1` at the identity.

So the implementers restrict to the invariant vectors, and the restrictions show that the net of
fixed points is diffeomorphism covariant. The group need not be finite.
-/

@[expose] public section

open Set ContinuousLinearMap Filter Topology
open scoped ContDiff

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every diffeomorphism `g` of the circle is joined to the identity by a smooth family with the
parameters in `[0, 1]`. -/
private theorem exists_smooth_family (g : circleDiffeoGroup) :
    ∃ (F : (Fin 1 → ℝ) → ℝ → ℝ) (h : {s : Fin 1 → ℝ | s 0 ∈ Icc (0 : ℝ) 1} → circleDiffeoGroup),
      ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ F p.1 p.2) ∧
      (∀ s t, (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) ∧
      h ⟨fun _ ↦ 0, by simp⟩ = 1 ∧ h ⟨fun _ ↦ 1, by simp⟩ = g := by
  obtain ⟨φ, hφ⟩ := exists_diffeoLift g
  let F (s : Fin 1 → ℝ) (t : ℝ) : ℝ := (1 - s 0) * t + s 0 * φ.val t
  have hF : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ F p.1 p.2) := by
    have := φ.contDiff
    fun_prop
  have hd (s : Fin 1 → ℝ) (t : ℝ) : HasDerivAt (F s) ((1 - s 0) + s 0 * deriv φ.val t) t := by
    have h : HasDerivAt (F s) ((1 - s 0) * 1 + s 0 * deriv φ.val t) t :=
      ((hasDerivAt_id' t).const_mul (1 - s 0)).add ((φ.hasDerivAt t).const_mul (s 0))
    rwa [mul_one] at h
  have hh (s : {s : Fin 1 → ℝ | s 0 ∈ Icc (0 : ℝ) 1}) : ∃ h : circleDiffeoGroup,
      ∀ t, h.val (circleTurnPoint t) = circleTurnPoint (F s t) := by
    refine exists_circleDiffeo_of_deriv_pos
      (hF.comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ ?_) fun t ↦ ?_
    · simp only [F, φ.add_one]
      ring
    · rw [(hd s t).deriv]
      obtain ⟨s, h0, h1⟩ := s
      have := φ.deriv_pos t
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos h this)
  choose h hh using hh
  refine ⟨F, h, hF, hh, ?_, ?_⟩ <;> refine Subtype.ext (Homeomorph.ext fun p ↦ ?_) <;>
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
  · rw [hh, circleDiffeoGroup_one_apply]
    simp [F]
  · rw [hh, hφ]
    simp [F]

/-- Eigenvectors of a unitary operator that are not orthogonal have the same eigenvalue. -/
private theorem eq_of_inner_ne_zero (u : unitary (H →L[ℂ] H)) {x y : H} {a b : ℂ} (ha : ‖a‖ = 1)
    (hx : (u : H →L[ℂ] H) x = a • x) (hy : (u : H →L[ℂ] H) y = b • y) (h : inner ℂ x y ≠ 0) :
    b = a := by
  have h1 := Unitary.inner_map_map u x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have h2 : (starRingEnd ℂ) a * b = 1 := mul_right_cancel₀ h (h1.trans (one_mul _).symm)
  have h3 : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    simp
  calc b = a * (starRingEnd ℂ) a * b := by rw [h3, one_mul]
    _ = a := by rw [mul_assoc, h2, mul_one]

/-- Let `U` be projectively continuous projective local implementers of the diffeomorphisms of the
circle for a net with the symmetry group `G`. If the `U g` commute with the members of `G` up to
phases, they commute with them. `module: fixed-point-diffeos.phase` -/
theorem LocalMobiusNet.IsSymmetryGroup.commute_implementer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    (hG : A.IsSymmetryGroup G)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A.toCircleNet circleDiffeoGroup U) (hc : IsProjectivelyContinuous U)
    (hz : ∀ u ∈ G, ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧
      (u : H →L[ℂ] H) * (U g : H →L[ℂ] H) = z • ((U g : H →L[ℂ] H) * (u : H →L[ℂ] H)))
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (g : circleDiffeoGroup) :
    Commute (u : H →L[ℂ] H) (U g : H →L[ℂ] H) := by
  choose χ hχ hχU using hz u hu
  have hΩ : A.vacuum ≠ 0 := norm_ne_zero_iff.1 (A.vacuum_norm ▸ one_ne_zero)
  have hU0 (k : circleDiffeoGroup) : (U k : H →L[ℂ] H) A.vacuum ≠ 0 := by
    rw [← norm_ne_zero_iff, Unitary.norm_map, A.vacuum_norm]
    exact one_ne_zero
  have heig (k : circleDiffeoGroup) : (u : H →L[ℂ] H) ((U k : H →L[ℂ] H) A.vacuum) =
      χ k • (U k : H →L[ℂ] H) A.vacuum := by
    have := DFunLike.congr_fun (hχU k) A.vacuum
    rwa [mul_apply_eq_comp, smul_apply, mul_apply_eq_comp, hG.vacuum u hu] at this
  -- the implementer of the identity is a scalar
  have hone : χ 1 = 1 := by
    obtain ⟨z, -, he⟩ := hU.projective_mul 1 1
    have h1 : (U 1 : H →L[ℂ] H) A.vacuum = z • A.vacuum := by
      have h2 := congrArg (star (U 1 : H →L[ℂ] H) * ·) he
      simp only [mul_one, mul_smul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul] at h2
      rw [h2]
      rfl
    refine smul_left_injective ℂ (hU0 1) ?_
    change χ 1 • (U 1 : H →L[ℂ] H) A.vacuum = (1 : ℂ) • (U 1 : H →L[ℂ] H) A.vacuum
    rw [← heig 1, one_smul, h1, map_smul, hG.vacuum u hu]
  obtain ⟨F, h, hF, hh, h0, h1⟩ := exists_smooth_family g
  have hconv : Convex ℝ {s : Fin 1 → ℝ | s 0 ∈ Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ)
  have hS := Subtype.preconnectedSpace hconv.isPreconnected
  have hloc : IsLocallyConstant fun s ↦ χ (h s) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hcont := hc 1 _ F h (fun _ _ _ ↦ hF.contDiffAt) hh A.vacuum
      ((U (h s) : H →L[ℂ] H) A.vacuum)
    have hne : ‖inner ℂ ((U (h s) : H →L[ℂ] H) A.vacuum) ((U (h s) : H →L[ℂ] H) A.vacuum)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (inner_self_ne_zero.2 (hU0 _))
    filter_upwards [hcont.continuousAt.eventually_ne hne] with s' hs'
    exact eq_of_inner_ne_zero u (hχ _) (heig _) (heig _) (norm_ne_zero_iff.1 hs')
  have hg : χ g = 1 := by
    have := hloc.apply_eq_of_preconnectedSpace ⟨fun _ ↦ 1, by simp⟩ ⟨fun _ ↦ 0, by simp⟩
    rwa [h0, h1, hone] at this
  have := hχU g
  rwa [hg, one_smul] at this

/-- If `A` is diffeomorphism covariant with implementers that commute with the symmetry group `G` up
to phases, the net of fixed points of `G` in `A` is diffeomorphism covariant.
`module: fixed-point-diffeos.covariant` -/
theorem IsFixedPointNet.isDiffeomorphismCovariant {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.IsDiffeomorphismCovariantWith G) :
    B.IsDiffeomorphismCovariant := by
  obtain ⟨U, hU, hc, hfix, hmob, hz⟩ := hA
  have hUG (g : circleDiffeoGroup) : ∀ u ∈ G, Commute (U g : H →L[ℂ] H) (u : H →L[ℂ] H) :=
    fun u hu ↦ (hG.commute_implementer hU hc hz hu g).symm
  have hUG' (g : circleDiffeoGroup) := Commute.star_left_of_forall_mem (hUG g)
  choose V hV using fun g ↦ LinearIsometry.exists_unitary_apply_eq h.range (U g) (hUG g)
  have hV' (g : circleDiffeoGroup) (ξ : K) :
      j (star (V g : K →L[ℂ] K) ξ) = star (U g : H →L[ℂ] H) (j ξ) :=
    LinearIsometry.apply_star_eq_of_commute h.range (hUG g) (hV g) ξ
  refine ⟨V, ⟨fun g I ↦ ?_, fun g I hI ↦ ?_, fun g k ↦ ?_⟩, fun n S F k hF hk ξ η ↦ ?_,
    fun g I hI ↦ VonNeumannAlgebra.mem_commutant_iff.2 fun T hT ↦ ?_, fun m ↦ ?_⟩
  · have hcov := hU.covariant g I
    refine Subset.antisymm ?_ fun T hT ↦ ?_
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨a, ha, haG, hTa⟩ := (h.mem_algebras I T).1 hT
      refine (h.mem_algebras _ _).2 ⟨_, hcov.subset (mem_image_of_mem _ ha), fun u hu ↦
        ((hUG g u hu).mul_left (haG u hu)).mul_left (hUG' g u hu), fun ξ ↦ ?_⟩
      simp only [mul_apply_eq_comp, hV, hTa, hV']
    · obtain ⟨a, ha, haG, hTa⟩ := (h.mem_algebras _ T).1 hT
      obtain ⟨a', ha', rfl⟩ := hcov.superset ha
      have hUU : star (U g : H →L[ℂ] H) * U g = 1 := Unitary.coe_star_mul_self _
      have ha'' : star (U g : H →L[ℂ] H) *
          ((U g : H →L[ℂ] H) * a' * star (U g : H →L[ℂ] H)) * U g = a' := by
        rw [mul_assoc (U g : H →L[ℂ] H), ← mul_assoc, hUU, one_mul, mul_assoc, hUU, mul_one]
      have hVV : (V g : K →L[ℂ] K) * star (V g : K →L[ℂ] K) = 1 := Unitary.coe_mul_star_self _
      refine ⟨star (V g : K →L[ℂ] K) * T * V g, (h.mem_algebras I _).2 ⟨a', ha', fun u hu ↦ ?_,
        fun ξ ↦ ?_⟩, ?_⟩
      · rw [← ha'']
        exact ((hUG' g u hu).mul_left (haG u hu)).mul_left (hUG g u hu)
      · conv_rhs => rw [← ha'']
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hV', hTa, hV]
        rfl
      · change (V g : K →L[ℂ] K) * (star (V g : K →L[ℂ] K) * T * V g) * star (V g : K →L[ℂ] K) = T
        rw [mul_assoc (star (V g : K →L[ℂ] K)), ← mul_assoc, hVV, one_mul, mul_assoc, hVV, mul_one]
  · exact (h.mem_algebras I _).2 ⟨_, hU.local_mem g I hI, hUG g, hV g⟩
  · obtain ⟨z, hz1, hz2⟩ := hU.projective_mul g k
    refine ⟨z, hz1, ?_⟩
    ext ξ
    refine j.injective ?_
    rw [mul_apply_eq_comp, smul_apply, map_smul, hV, hV, hV, ← mul_apply_eq_comp, hz2, smul_apply]
  · refine (hc n S F k hF hk (j ξ) (j η)).congr fun s ↦ ?_
    rw [← hV, j.inner_map_map]
  · obtain ⟨a, ha, -, hTa⟩ := (h.mem_algebras I T).1 hT
    ext ξ
    refine j.injective ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hTa, hV, hV, hTa, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.1 (hfix g I hI) a ha]
  · obtain ⟨g, hg, z, hz1, hz2⟩ := hmob m
    refine ⟨g, hg, z, hz1, ?_⟩
    ext ξ
    refine j.injective ?_
    rw [hV, hz2, smul_apply, smul_apply, map_smul, h.map_U]

end CftAnyons
