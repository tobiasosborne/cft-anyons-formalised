/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.LocalTower
import CftAnyons.ForMathlib.CompressionReducing
import CftAnyons.ForMathlib.KaplanskyDensity
import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.ForMathlib.WeakCoefficientLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Representatives and weak limits for algebras of eventual inner supports

The first theorem lifts a locally normal family of representations of a circle net to the eventual
support algebras. The second one turns bounded operators that commute with an arc at every late
stage into one operator in the commutant of the eventual support algebra of the arc. -/

public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

section normal
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Self-adjoint contractions of the bicommutant of a norm-closed algebra `D` are pointwise limits
of contractions in `D`. -/
private theorem mem_closure_unitBall (D : StarSubalgebra ℂ (H →L[ℂ] H))
    (hD : IsClosed (D : Set (H →L[ℂ] H))) {a : H →L[ℂ] H}
    (ha : a ∈ Set.centralizer (Set.centralizer (D : Set (H →L[ℂ] H))))
    (hsa : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) :
    (show H →Lₚₜ[ℂ] H from a) ∈ closure {X : H →Lₚₜ[ℂ] H |
      (show H →L[ℂ] H from X) ∈ D ∧ ‖(show H →L[ℂ] H from X)‖ ≤ 1} := by
  have hbasis := (PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis
    (Metric.nhds_basis_ball (x := (0 : H)))).nhds_of_zero (show H →Lₚₜ[ℂ] H from a)
  refine (mem_closure_iff_nhds_basis hbasis).2 fun ⟨s, δ⟩ ⟨hs, hδ⟩ ↦ ?_
  obtain ⟨n, f, -, rfl⟩ := Set.Finite.fin_param hs
  obtain ⟨z, hz, -, hzn, htest⟩ :=
    StarSubalgebra.exists_norm_le_one_forall_norm_sub_lt D hD a ha hsa hn f hδ
  refine ⟨z, ⟨hz, hzn⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  change dist (z (f i) - a (f i)) (0 : H) < δ
  simpa [dist_eq_norm, norm_sub_rev] using htest i

/-- A von Neumann algebra is closed for pointwise convergence. -/
private theorem isClosed_pointwise (N : VonNeumannAlgebra K) :
    IsClosed {X : K →Lₚₜ[ℂ] K | (show K →L[ℂ] K from X) ∈ N} := by
  have h : {X : K →Lₚₜ[ℂ] K | (show K →L[ℂ] K from X) ∈ N} =
      ⋂ c ∈ Set.centralizer (N : Set (K →L[ℂ] K)), ⋂ ξ : K,
        {X : K →Lₚₜ[ℂ] K | c (X ξ) = X (c ξ)} := by
    ext X
    simp only [Set.mem_iInter]
    exact (Set.ext_iff.1 N.centralizer_centralizer (show K →L[ℂ] K from X)).symm.trans
      ⟨fun h c hc ξ ↦ DFunLike.congr_fun (h c hc) ξ,
        fun h c hc ↦ ContinuousLinearMap.ext (h c hc)⟩
  rw [h]
  exact isClosed_biInter fun c _ ↦ isClosed_iInter fun ξ ↦
    isClosed_eq (c.continuous.comp (continuous_eval_const ξ)) (continuous_eval_const (c ξ))

/-- A locally normal representation that maps generators of the algebra of an arc into a von Neumann
algebra maps the whole algebra into it. -/
private theorem CircleNet.IsLocallyNormalRep.map_mem {A : CircleNet H} {I : ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep {I} π) (N : VonNeumannAlgebra K)
    {S : Set (H →L[ℂ] H)} (hS : (A.algebras I : Set (H →L[ℂ] H)) = S.centralizer.centralizer)
    (hSN : ∀ b ∈ S, π b ∈ N) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : π a ∈ N := by
  have hI : I ∈ ({I} : Set ProperArc) := rfl
  let M := A.algebras I
  let D : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {b | b ∈ M ∧ π b ∈ N}
      add_mem' := fun {b d} hb hd ↦ ⟨add_mem hb.1 hd.1, by
        rw [hπ.map_add I hI b hb.1 d hd.1]; exact add_mem hb.2 hd.2⟩
      mul_mem' := fun {b d} hb hd ↦ ⟨mul_mem hb.1 hd.1, by
        rw [hπ.map_mul I hI b hb.1 d hd.1]; exact mul_mem hb.2 hd.2⟩
      star_mem' := fun {b} hb ↦ ⟨star_mem hb.1, by
        rw [hπ.map_star I hI b hb.1]; exact star_mem hb.2⟩
      algebraMap_mem' := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        refine ⟨M.toStarSubalgebra.smul_mem (one_mem _) z, ?_⟩
        rw [hπ.map_smul I hI z 1 (one_mem _), hπ.map_one]
        exact N.toStarSubalgebra.smul_mem (one_mem _) z }
  have hlip : LipschitzOnWith 1 π M := LipschitzOnWith.of_dist_le_mul fun b hb d hd ↦ by
    have h := hπ.map_add I hI (b - d) (sub_mem hb hd) d hd
    rw [sub_add_cancel] at h
    rw [dist_eq_norm, dist_eq_norm, h, add_sub_cancel_right, NNReal.coe_one, one_mul]
    exact hπ.norm_apply_le hI (sub_mem hb hd)
  have hDclosed : IsClosed (D : Set (H →L[ℂ] H)) :=
    hlip.continuousOn.preimage_isClosed_of_isClosed M.isClosed N.isClosed
  have hSD : S ⊆ D := fun b hb ↦
    ⟨by rw [← SetLike.mem_coe, hS]; exact Set.subset_centralizer_centralizer hb, hSN b hb⟩
  -- Self-adjoint contractions: Kaplansky density and normality on the unit ball.
  have hball (b : H →L[ℂ] H) (hb : b ∈ M) (hsa : IsSelfAdjoint b) (hn : ‖b‖ ≤ 1) : π b ∈ N := by
    have hbD : b ∈ Set.centralizer (Set.centralizer (D : Set (H →L[ℂ] H))) :=
      Set.centralizer_subset (Set.centralizer_subset hSD) (hS ▸ hb)
    have hsub : {X : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from X) ∈ D ∧ ‖(show H →L[ℂ] H from X)‖ ≤ 1} ⊆
        {X : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from X) ∈ (M : Set (H →L[ℂ] H)) ∧
          ‖(show H →L[ℂ] H from X)‖ ≤ 1} := fun X hX ↦ ⟨hX.1.1, hX.2⟩
    have h := ((hπ.normal I hI 1 b ⟨hb, hn⟩).mono hsub).mem_closure
      (mem_closure_unitBall D hDclosed hbD hsa hn)
      (t := {X : K →Lₚₜ[ℂ] K | (show K →L[ℂ] K from X) ∈ N}) (fun X hX ↦ hX.1.2)
    exact (isClosed_pointwise N).closure_eq.subset h
  have hsa (b : H →L[ℂ] H) (hb : b ∈ M) (hs : IsSelfAdjoint b) : π b ∈ N := by
    let r : ℝ := ‖b‖ + 1
    have hr : 0 < r := by positivity
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hbr : (r : ℂ)⁻¹ • b ∈ M := M.toStarSubalgebra.smul_mem hb _
    have h := hball ((r : ℂ)⁻¹ • b) hbr (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) hs) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div,
        div_le_one hr]
      exact (lt_add_one _).le)
    rw [← smul_inv_smul₀ hrC b, hπ.map_smul I hI _ _ hbr]
    exact N.toStarSubalgebra.smul_mem h _
  let x : M.toStarSubalgebra := ⟨a, ha⟩
  have hre := (realPart x).val.property
  have him := (imaginaryPart x).val.property
  have hsum : ((realPart x : M.toStarSubalgebra) : H →L[ℂ] H) +
      Complex.I • ((imaginaryPart x : M.toStarSubalgebra) : H →L[ℂ] H) = a :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart x)
  rw [← hsum, hπ.map_add I hI _ hre _ (M.toStarSubalgebra.smul_mem him _),
    hπ.map_smul I hI _ _ him]
  exact add_mem (hsa _ hre (congrArg Subtype.val (realPart x).property))
    (N.toStarSubalgebra.smul_mem (hsa _ him (congrArg Subtype.val (imaginaryPart x).property)) _)

end normal

namespace StageTower.Observables.Local

/-- Let `ϖ` be a locally normal family of representations of an inner continuous net and `J` an
isometry into the space of the stage representations. If the elements of every inner arc have
bounded local representatives that converge strongly with their adjoints on the range of `J`, then
every `ϖ I a` lifts to an element of the eventual support algebra of `I` that reduces this range.
`module: joint-compression-rules.contains` -/
theorem exists_eventualSupport_of_representatives {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] {𝓗 H K G : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : StageTower E 𝓗} {O : T.Observables} (L : O.Local) {A : CircleNet H}
    (hA : A.IsInnerContinuous) {ϖ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hϖ : A.IsLocallyNormalFamily Set.univ ϖ)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) (J : K →ₗᵢ[ℂ] G)
    (hrep : ∀ ⦃I₀ I : ProperArc⦄, I₀.CompactlyInside I → ∀ a ∈ A.algebras I₀,
      ∃ (x : ∀ k, O.𝔄 k) (C : ℝ), (∀ᶠ k in atTop, x k ∈ L.arc k I) ∧ (∀ k, ‖x k‖ ≤ C) ∧
        (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (ϖ I₀ a ξ)))) ∧
        ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (ϖ I₀ (adjoint a) ξ))))
    (I : ProperArc) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
    ∃ Z ∈ L.eventualSupport σ I, Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L ϖ I a ∧
      adjoint Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L ϖ I (adjoint a) := by
  have hstar {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
      ϖ I (adjoint a) = adjoint (ϖ I a) := (hϖ.rep I (Set.mem_univ I)).map_star I rfl a ha
  obtain ⟨N, hN⟩ := (L.eventualSupport σ I).exists_mem_iff_exists_lift J
  rw [hstar ha, ← hN]
  refine (hϖ.rep I (Set.mem_univ I)).map_mem N (hA I) (fun b hb ↦ ?_) ha
  obtain ⟨I₀, hI₀, hb⟩ := Set.mem_iUnion₂.1 hb
  rw [← hϖ.compatible I₀ (Set.mem_univ _) I (Set.mem_univ _) (subset_closure.trans hI₀) b hb, hN,
    ← hstar hb]
  -- The representatives of `b` have a weak limit in the eventual support algebra.
  obtain ⟨U, hI₀U, hUI⟩ := ProperArc.exists_compactlyInside_between hI₀
  obtain ⟨W, hI₀W, hWU⟩ := ProperArc.exists_compactlyInside_between hI₀U
  obtain ⟨x, C, hx, hC, hlim, hlimStar⟩ := hrep hI₀W b hb
  have hmem : ∀ᶠ k in atTop, σ k (x k) ∈ L.eventualSupport σ I := by
    filter_upwards [hx, L.eventually_carry_mem hWU] with k hk hcarry
    rw [← SetLike.mem_coe, L.coe_eventualSupport]
    exact Set.subset_centralizer_centralizer
      ⟨k, x k, U, hUI, Eventually.of_forall fun l h ↦ hcarry l h (x k) hk, rfl⟩
  have hF : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z, hZ, hZlim⟩ := (L.eventualSupport σ I).exists_tendsto_inner_of_norm_le (.of atTop)
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) (x k)).trans (hC k)) (hF hmem)
  refine ⟨Z, hZ, ContinuousLinearMap.ext fun ξ ↦ ?_, ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  · exact apply_eq_of_tendsto_inner hZlim ((hlim ξ).mono_left hF)
  · have h := (hlimStar ξ).mono_left hF
    simp only [map_star] at h
    exact apply_eq_of_tendsto_inner (tendsto_inner_star hZlim) h

/-- Bounded operators `D k` that commute, for every arc compactly inside `I`, with the elements
of that arc at every late stage have one weak limit point `X` with the same bound that commutes with
the eventual support algebra of `I`. Every matrix coefficient of the `D k` that converges has the
coefficient of `X` as its limit. `module: joint-compression-rules.intertwines` -/
theorem exists_commute_eventualSupport_of_bounded {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] {𝓗 G : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : StageTower E 𝓗} {O : T.Observables} (L : O.Local) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x) (I : ProperArc)
    (D : ℕ → G →L[ℂ] G) {c : ℝ} (hc : ∀ k, ‖D k‖ ≤ c)
    (hD : ∀ I₀ : ProperArc, I₀.CompactlyInside I →
      ∀ᶠ k in atTop, ∀ y ∈ L.arc k I₀, Commute (σ k y) (D k)) :
    ∃ X : G →L[ℂ] G, ‖X‖ ≤ c ∧ (∀ Z ∈ L.eventualSupport σ I, Commute Z X) ∧
      ∀ (ξ η : G) (z : ℂ), Tendsto (fun k ↦ inner ℂ η (D k ξ)) atTop (𝓝 z) →
        inner ℂ η (X ξ) = z := by
  have hF : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨X, hX, hlim⟩ := exists_tendsto_inner_of_norm_le (.of atTop) hc
  refine ⟨X, hX, fun Z hZ ↦ ?_, fun ξ η z h ↦ tendsto_nhds_unique (hlim ξ η) (h.mono_left hF)⟩
  rw [← SetLike.mem_coe, L.coe_eventualSupport] at hZ
  refine (hZ X ?_).symm
  rintro _ ⟨k, x, U, hU, hx, rfl⟩
  refine commute_of_tendsto_inner hlim (hF ?_)
  filter_upwards [eventually_ge_atTop k, hx, hD U hU] with l hkl hl hcomm
  simpa only [hσcarry hkl x] using hcomm _ (hl hkl)

end StageTower.Observables.Local

end CftAnyons
