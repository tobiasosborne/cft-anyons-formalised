/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.SectorClauses
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.SectorIntervalAlgebrasInputs
import CftAnyons.Results.Limits.EventualSupportAlgebra
import CftAnyons.Results.Limits.JointCompressionRules
import CftAnyons.Results.Nets.ExteriorRun

/-!
# The joint interval algebras of the lattice models of a list of sectors

The interval algebra of a proper arc on the sum of the limit spaces, compressed by its reducing
elements, contains the direct sum of the local representations of the net. For an arc shorter than
the length of the exterior comparison it consists of them.

## Main results

* `CategoryTheory.Center.SectorModel.mem_jointCompression`: the lower inclusion, for every arc.
* `CategoryTheory.Center.SectorModel.exists_of_mem_jointCompression`: the upper inclusion.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ExactPairing CftAnyons Filter Topology ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace

universe w v u

namespace CftAnyons

/-! ### Diagonal operators on finite sums -/

section blocks

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)]
  [∀ s, InnerProductSpace ℂ (G s)]

omit [Fintype ι] in
private theorem blockDiag_single [DecidableEq ι] (T : ∀ s, G s →L[ℂ] G s) (s : ι) (x : G s) :
    blockDiag T (PiLp.single 2 s x) = PiLp.single 2 s (T s x) := by
  ext t
  rw [blockDiag_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [PiLp.single_eq_of_ne _ h]

omit [Fintype ι] in
private theorem blockOp_single [DecidableEq ι] {o s : ι} (T : G o →L[ℂ] G s) (x : G o) :
    blockOp o s T (PiLp.single 2 o x) = PiLp.single 2 s (T x) := by
  rw [blockOp_apply, PiLp.single_eq_same]

omit [Fintype ι] in
/-- A block commutes with a diagonal operator if it intertwines the two entries. -/
private theorem commute_blockDiag_blockOp [DecidableEq ι] {T : ∀ s, G s →L[ℂ] G s} {o s : ι}
    {D : G o →L[ℂ] G s} (h : T s ∘L D = D ∘L T o) : Commute (blockDiag T) (blockOp o s D) := by
  ext1 x
  change blockDiag T (blockOp o s D x) = blockOp o s D (blockDiag T x)
  rw [blockOp_apply, blockOp_apply, blockDiag_single, blockDiag_apply]
  exact congrArg _ (DFunLike.congr_fun h (x o))

private theorem norm_blockOp_le [DecidableEq ι] {o s : ι} (D : G o →L[ℂ] G s) :
    ‖blockOp o s D‖ ≤ ‖D‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    rw [blockOp_apply, PiLp.norm_single]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x o) (norm_nonneg _))

omit [Fintype ι] in
/-- An operator that commutes with the projections onto the summands is diagonal. -/
private theorem exists_blockDiag_eq [DecidableEq ι] {Z : PiLp 2 G →L[ℂ] PiLp 2 G}
    (h : ∀ s, Commute Z (blockOp s s 1)) : ∃ T : ∀ s, G s →L[ℂ] G s, Z = blockDiag T := by
  refine ⟨fun s ↦ PiLp.proj 2 G s ∘L Z ∘L
    (PiLp.continuousLinearEquiv 2 ℂ G).symm.toContinuousLinearMap ∘L single ℂ G s, ?_⟩
  ext x s
  have h₁ := congrArg (fun y : PiLp 2 G ↦ y s) (DFunLike.congr_fun (h s) x)
  change Z (blockOp s s 1 x) s = blockOp s s 1 (Z x) s at h₁
  rw [blockOp_apply, blockOp_apply, PiLp.single_eq_same] at h₁
  exact h₁.symm

omit [Fintype ι] in
private theorem tendsto_piLp {α : Type*} {l : Filter α} {f : α → PiLp 2 G} {x : PiLp 2 G}
    (h : ∀ s, Tendsto (fun a ↦ f a s) l (𝓝 (x s))) : Tendsto f l (𝓝 x) :=
  ((PiLp.continuousLinearEquiv 2 ℂ G).symm.continuous.tendsto _).comp (tendsto_pi_nhds.2 h)

/-- The direct sum of isometries. -/
private noncomputable def sumIsometry {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] (J : ∀ s, K s →ₗᵢ[ℂ] G s) : PiLp 2 K →ₗᵢ[ℂ] PiLp 2 G where
  toFun x := WithLp.toLp 2 fun s ↦ J s (x s)
  map_add' x y := by ext s; simp
  map_smul' c x := by ext s; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 fun s ↦ J s (x s)‖ = ‖x‖
    simp [PiLp.norm_eq_of_L2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [∀ s, CompleteSpace (G s)]

/-- The direct sum of finitely many locally normal families is one. -/
private theorem isLocallyNormalFamily_diagonalOp {A : CircleNet H} {S : Set ProperArc}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (G s →L[ℂ] G s)}
    (hπ : ∀ s, A.IsLocallyNormalFamily S (π s)) :
    A.IsLocallyNormalFamily S fun I a ↦ diagonalOp fun s ↦ π s I a where
  rep I hI := by
    have h s := (hπ s).rep I hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg diagonalOp (funext fun s ↦ (h s).map_one)).trans (map_one diagonalOp)
    · exact fun J hJ a ha b hb ↦ (congrArg diagonalOp
        (funext fun s ↦ (h s).map_add J hJ a ha b hb)).trans (map_add diagonalOp _ _)
    · exact fun J hJ z a ha ↦ (congrArg diagonalOp
        (funext fun s ↦ (h s).map_smul J hJ z a ha)).trans (map_smul diagonalOp z _)
    · exact fun J hJ a ha b hb ↦ (congrArg diagonalOp
        (funext fun s ↦ (h s).map_mul J hJ a ha b hb)).trans (map_mul diagonalOp _ _)
    · exact fun J hJ a ha ↦ (congrArg diagonalOp
        (funext fun s ↦ (h s).map_star J hJ a ha)).trans (map_star diagonalOp _)
    · intro J hJ r X hX
      refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ξ ↦ tendsto_piLp fun s ↦ ?_
      exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 ((h s).normal J hJ r X hX) (ξ s)
  compatible I hI J hJ hIJ a ha :=
    congrArg diagonalOp (funext fun s ↦ (hπ s).compatible I hI J hJ hIJ a ha)

end blocks

/-! ### Reducing operators -/

section reducing

variable {K G : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (J : K →ₗᵢ[ℂ] G)

private theorem adjoint_apply_self (ξ : K) : adjoint J.toContinuousLinearMap (J ξ) = ξ :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self J.toContinuousLinearMap).1 J.norm_map) ξ

/-- An operator that commutes with the range projection of `J` intertwines its compression. -/
private theorem reducing_rules {Z : G →L[ℂ] G} {B : K →L[ℂ] K}
    (hZ : Commute Z (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap))
    (hB : B = adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) :
    (∀ ξ, Z (J ξ) = J (B ξ)) ∧
      ∀ η, adjoint J.toContinuousLinearMap (Z η) = B (adjoint J.toContinuousLinearMap η) := by
  have h (η : G) : Z (J (adjoint J.toContinuousLinearMap η)) =
    J (adjoint J.toContinuousLinearMap (Z η)) := DFunLike.congr_fun hZ η
  subst hB
  refine ⟨fun ξ ↦ ?_, fun η ↦ ?_⟩
  · have := h (J ξ)
    rwa [adjoint_apply_self] at this
  · change _ = adjoint J.toContinuousLinearMap (Z (J (adjoint J.toContinuousLinearMap η)))
    rw [h, adjoint_apply_self]

/-- If `Z` and its adjoint intertwine `b` and its adjoint, then `J†` intertwines too. -/
private theorem adjoint_apply_of_intertwines {Z : G →L[ℂ] G} {b : K →L[ℂ] K}
    (h : ∀ ξ, adjoint Z (J ξ) = J (adjoint b ξ)) (η : G) :
    adjoint J.toContinuousLinearMap (Z η) = b (adjoint J.toContinuousLinearMap η) := by
  refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [adjoint_inner_right, ← adjoint_inner_left b, adjoint_inner_right, ← adjoint_inner_left Z]
  exact congrArg (⟪·, η⟫_ℂ) (h ξ)

omit [CompleteSpace K] [CompleteSpace G] in
/-- Bounded representatives on the stages converge on the image of the limit space. -/
private theorem tendsto_apply_of_representatives {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] {Λ : ∀ k, K →L[ℂ] E k} {j : ∀ k, E k →ₗᵢ[ℂ] G}
    (hJ : ∀ ξ, Tendsto (fun k ↦ j k (Λ k ξ)) atTop (𝓝 (J ξ))) {S : ℕ → G →L[ℂ] G}
    {p : ∀ k, E k →L[ℂ] E k} (hS : ∀ k ψ, S k (j k ψ) = j k (p k ψ)) {c : ℝ} (hc : ∀ k, ‖S k‖ ≤ c)
    {ξ ζ : K} (h : Tendsto (fun k ↦ ‖p k (Λ k ξ) - Λ k ζ‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ S k (J ξ)) atTop (𝓝 (J ζ)) := by
  have h₁ : Tendsto (fun k ↦ S k (J ξ - j k (Λ k ξ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ((S k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _))) ?_
    simpa using (tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := J ξ)).sub (hJ ξ)).norm
  have h₂ : Tendsto (fun k ↦ j k (p k (Λ k ξ) - Λ k ζ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ ((j k).norm_map _).le) h
  have h₃ := (h₁.add h₂).add (hJ ζ)
  rw [add_zero, zero_add] at h₃
  refine h₃.congr fun k ↦ ?_
  rw [map_sub, map_sub, hS]
  abel

end reducing

/-! ### The interval algebra on the sum of the limit spaces -/

namespace StageTower.Observables.Local

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  [∀ k, CompleteSpace (E k)] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  [CompleteSpace 𝓗] {T : StageTower E 𝓗} {O : T.Observables} (L : O.Local)
  {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)]
  [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
  (σ : ∀ s k, O.𝔄 k →⋆ₐ[ℂ] (G s →L[ℂ] G s))

/-- The elements of the interval algebra are diagonal, because its generators are. -/
private theorem exists_diagonalOp_eq {I : ProperArc} {Z : PiLp 2 G →L[ℂ] PiLp 2 G}
    (hZ : Z ∈ L.eventualSupport (fun k ↦ sumRep fun s ↦ σ s k) I) :
    ∃ T : ∀ s, G s →L[ℂ] G s, Z = diagonalOp T := by
  classical
  have hZ' : Z ∈ (L.eventualSupport (fun k ↦ sumRep fun s ↦ σ s k) I : Set _) := hZ
  rw [coe_eventualSupport] at hZ'
  refine exists_blockDiag_eq fun s ↦ (hZ' (blockOp s s 1) ?_).symm
  rintro _ ⟨k, x, -, -, -, rfl⟩
  have h : (σ s k x) ∘L (1 : G s →L[ℂ] G s) = 1 ∘L σ s k x := by ext; rfl
  exact (commute_blockDiag_blockOp (T := fun s ↦ σ s k x) h).eq

/-- Operators between the stages of two summands that intertwine the algebra of the arc `I` have a
limit block that intertwines the interval algebra of `I`. -/
private theorem exists_intertwining_block
    (hσ : ∀ s k x, σ s (k + 1) (O.α k x) = σ s k x) (I : ProperArc) {o s : ι}
    {E₁ E₂ : ℕ → Type*} [∀ k, NormedAddCommGroup (E₁ k)] [∀ k, InnerProductSpace ℂ (E₁ k)]
    [∀ k, CompleteSpace (E₁ k)] [∀ k, NormedAddCommGroup (E₂ k)]
    [∀ k, InnerProductSpace ℂ (E₂ k)] [∀ k, CompleteSpace (E₂ k)]
    {p₁ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (E₁ k →L[ℂ] E₁ k)} {p₂ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (E₂ k →L[ℂ] E₂ k)}
    {j₁ : ∀ k, E₁ k →ₗᵢ[ℂ] G o} {j₂ : ∀ k, E₂ k →ₗᵢ[ℂ] G s}
    (h₁ : ∀ k x ψ, σ o k x (j₁ k ψ) = j₁ k (p₁ k x ψ))
    (h₂ : ∀ k x ψ, σ s k x (j₂ k ψ) = j₂ k (p₂ k x ψ))
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {Λ₁ : ∀ k, K₁ →L[ℂ] E₁ k} {Λ₂ : ∀ k, K₂ →L[ℂ] E₂ k} {J₁ : K₁ →ₗᵢ[ℂ] G o} {J₂ : K₂ →ₗᵢ[ℂ] G s}
    (hJ₁ : ∀ η, Tendsto (fun k ↦ j₁ k (Λ₁ k η)) atTop (𝓝 (J₁ η)))
    (hJ₂ : ∀ ξ, Tendsto (fun k ↦ j₂ k (Λ₂ k ξ)) atTop (𝓝 (J₂ ξ)))
    {D : ∀ k, E₁ k →L[ℂ] E₂ k} {c : ℝ} (hc : ∀ k, ‖D k‖ ≤ c)
    (hD : ∀ᶠ k in atTop, ∀ y ∈ L.arc k I, p₂ k y ∘L D k = D k ∘L p₁ k y) {W : K₁ →L[ℂ] K₂}
    (hW : ∀ ξ η, Tendsto (fun k ↦ ⟪Λ₂ k ξ, D k (Λ₁ k η)⟫_ℂ) atTop (𝓝 ⟪ξ, W η⟫_ℂ)) :
    ∃ X : G o →L[ℂ] G s, (∀ Z : ∀ s, G s →L[ℂ] G s,
        diagonalOp Z ∈ L.eventualSupport (fun k ↦ sumRep fun s ↦ σ s k) I →
          ∀ φ, Z s (X φ) = X (Z o φ)) ∧ ∀ ξ η, ⟪J₂ ξ, X (J₁ η)⟫_ℂ = ⟪ξ, W η⟫_ℂ := by
  classical
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  let Y (k : ℕ) : G o →L[ℂ] G s :=
    (j₂ k).toContinuousLinearMap ∘L D k ∘L adjoint (j₁ k).toContinuousLinearMap
  have hY (k) (ψ : E₁ k) : Y k (j₁ k ψ) = j₂ k (D k ψ) :=
    congrArg (fun φ ↦ j₂ k (D k φ)) (adjoint_apply_self (j₁ k) ψ)
  have hYn (k) : ‖Y k‖ ≤ c := by
    refine opNorm_le_bound _ hc0 fun φ ↦ ?_
    change ‖j₂ k (D k (adjoint (j₁ k).toContinuousLinearMap φ))‖ ≤ _
    rw [(j₂ k).norm_map]
    refine ((D k).le_opNorm _).trans (mul_le_mul (hc k) ?_ (norm_nonneg _) hc0)
    refine (le_opNorm _ φ).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact (j₁ k).norm_toContinuousLinearMap_le
  have hcomm (I₀ : ProperArc) (hI₀ : I₀.CompactlyInside I) : ∀ᶠ k in atTop, ∀ y ∈ L.arc k I₀,
      Commute (sumRep (fun s ↦ σ s k) y) (blockOp o s (Y k)) := by
    filter_upwards [hD] with k hk y hy
    refine commute_blockDiag_blockOp (T := fun s ↦ σ s k y) ?_
    ext1 φ
    change σ s k y (j₂ k (D k (adjoint (j₁ k).toContinuousLinearMap φ))) =
      j₂ k (D k (adjoint (j₁ k).toContinuousLinearMap (σ o k y φ)))
    rw [h₂, adjoint_apply_of_intertwines (j₁ k) (Z := σ o k y) (b := p₁ k y) fun ψ ↦ by
      rw [← star_eq_adjoint, ← star_eq_adjoint, ← map_star, ← map_star, h₁]]
    exact congrArg (j₂ k)
      (DFunLike.congr_fun (hk y (L.arc_mono k (subset_closure.trans hI₀) hy)) _)
  obtain ⟨X, -, hX, hlim⟩ := L.exists_commute_eventualSupport_of_bounded
    (fun k ↦ sumRep fun s ↦ σ s k)
    (fun k l h x ↦ congrArg diagonalOp (funext fun s ↦ O.apply_carry (σ s) (hσ s) h x)) I
    (fun k ↦ blockOp o s (Y k)) (fun k ↦ (norm_blockOp_le _).trans (hYn k)) hcomm
  refine ⟨PiLp.proj 2 G s ∘L X ∘L
    (PiLp.continuousLinearEquiv 2 ℂ G).symm.toContinuousLinearMap ∘L single ℂ G o, ?_, ?_⟩
  · intro Z hZ φ
    have h := congrArg (fun y : PiLp 2 G ↦ y s) (DFunLike.congr_fun (hX _ hZ) (PiLp.single 2 o φ))
    change Z s (X (PiLp.single 2 o φ) s) = X (blockDiag Z (PiLp.single 2 o φ)) s at h
    rwa [blockDiag_single] at h
  · intro ξ η
    have h := hlim (PiLp.single 2 o (J₁ η)) (PiLp.single 2 s (J₂ ξ)) ⟪ξ, W η⟫_ℂ ?_
    · rwa [PiLp.inner_single_left] at h
    simp only [blockOp_single, PiLp.inner_single_left, PiLp.single_eq_same]
    -- replace the two vectors by their approximations on the stages
    have ha : Tendsto (fun k ↦ ⟪J₂ ξ - j₂ k (Λ₂ k ξ), Y k (J₁ η)⟫_ℂ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (((Y k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hYn k) (norm_nonneg _))) (norm_nonneg _))) ?_
      simpa using ((tendsto_const_nhds (x := J₂ ξ)).sub (hJ₂ ξ)).norm.mul_const (c * ‖J₁ η‖)
    have hb : Tendsto (fun k ↦ ⟪j₂ k (Λ₂ k ξ), Y k (J₁ η - j₁ k (Λ₁ k η))⟫_ℂ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (((Y k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hYn k) (norm_nonneg _))) (norm_nonneg _))) ?_
      simpa using (hJ₂ ξ).norm.mul
        (((tendsto_const_nhds (x := J₁ η)).sub (hJ₁ η)).norm.const_mul c)
    have hs := (ha.add hb).add (hW ξ η)
    rw [add_zero, zero_add] at hs
    refine hs.congr fun k ↦ ?_
    rw [map_sub, hY, inner_sub_left, inner_sub_right, (j₂ k).inner_map_map]
    ring

end StageTower.Observables.Local

end CftAnyons

namespace CategoryTheory.Center

section helpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] {K : ι → Type w}
  [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
  {ζ : ι → Puncture C} {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
  {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
  {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
  {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
  {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}

omit [Fintype ι] in
/-- The idle letters are a part of the letters of the clock. -/
private theorem isObjectCopies_idleLetters {n R d : ℕ} {B : C}
    {l : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ B} (hl : IsObjectCopies l) :
    IsObjectCopies (idleLetters P l) := by
  constructor
  · rintro ⟨o, _ | s⟩
    exacts [hl.1 _, hl.1 _]
  · rintro ⟨o, _ | s⟩ ⟨o', _ | s'⟩ h
    · refine hl.2 ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.R, ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦ h ?_
      have h₂ := congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h').2)) (0 : Fin 1)
      exact congrArg (·, none) h₂
    · exact hl.2 ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.B0 s', ⟨fun _ ↦ o', trivial⟩⟩
        fun h' ↦ nomatch congrArg Sigma.fst h'
    · exact hl.2 ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.R, ⟨fun _ ↦ o', trivial⟩⟩
        fun h' ↦ nomatch congrArg Sigma.fst h'
    · refine hl.2 ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.B0 s', ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦ h ?_
      obtain rfl := ClockLetter.B0.inj (congrArg Sigma.fst h')
      have h₂ := congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h').2)) (0 : Fin 1)
      exact congrArg (·, some s) h₂

private theorem tendsto_n (F : FiniteSpinTower A Rot X₀) : Tendsto F.n atTop atTop :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have := NeZero.pos (F.n k)
    rw [F.n_succ]; omega).tendsto_atTop

/-- For every arc there is an operator in the interval algebra that restricts to the
representation of the net on the images of all sectors at once. -/
private theorem SectorModel.exists_diagonalOp_mem (𝓛 : SectorModel Y Y' P F T W)
    (hζ : IsTwistMatching ζ spin) (hA : A.IsInnerContinuous)
    (hπ : ∀ s, A.IsLocallyNormalFamily Set.univ (π s)) {G : ι → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
    {j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G s}
    {J : ∀ s, K s →ₗᵢ[ℂ] G s} {σ : ∀ s k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)}
    (hJ : ∀ s ξ, Tendsto (fun k ↦ j s k ((𝓛.tower s).Λ k ξ)) atTop (𝓝 (J s ξ)))
    (hσ : ∀ s k x ψ, σ s k x (j s k ψ) = j s k (stagePunctureProjection (ζ s) Y _ x ψ))
    (s₀ : ι) (I : ProperArc) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
    ∃ Z : ∀ s, G s →L[ℂ] G s,
      diagonalOp Z ∈ (𝓛.loc s₀).eventualSupport (fun k ↦ sumRep fun s ↦ σ s k) I ∧
      ∀ s, (∀ ξ, Z s (J s ξ) = J s (π s I a ξ)) ∧
        ∀ ξ, adjoint (Z s) (J s ξ) = J s (adjoint (π s I a) ξ) := by
  have hR k : NeZero (W.R k) := ⟨(two_pos.trans_le (W.two_le_R k)).ne'⟩
  have hm k : NeZero (W.m k) := ⟨(W.m_pos k).ne'⟩
  have hrep : ∀ ⦃I₀ I₁ : ProperArc⦄, I₀.CompactlyInside I₁ → ∀ b ∈ A.algebras I₀,
      ∃ (x : ∀ k, StageAlgebra C Y (W.size k)) (C : ℝ),
        (∀ᶠ k in atTop, x k ∈ (𝓛.loc s₀).arc k I₁) ∧ (∀ k, ‖x k‖ ≤ C) ∧
        (∀ ξ, Tendsto (fun k ↦ sumRep (fun s ↦ σ s k) (x k) (sumIsometry J ξ)) atTop
          (𝓝 (sumIsometry J (diagonalOp (fun s ↦ π s I₀ b) ξ)))) ∧
        ∀ ξ, Tendsto (fun k ↦ sumRep (fun s ↦ σ s k) (star (x k)) (sumIsometry J ξ)) atTop
          (𝓝 (sumIsometry J (diagonalOp (fun s ↦ π s I₀ (adjoint b)) ξ))) := by
    intro I₀ I₁ hI b hb
    obtain ⟨x, hx, hn, h⟩ := exists_sectorRepresentatives Y Y' F T hζ (R := W.R) (m := W.m)
      (fun k ↦ isObjectCopies_idleLetters (W.isObjectCopies k)) hI hb
    have hc s k : ‖σ s k (x k)‖ ≤ ‖b‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (σ s k) _).trans (hn k)
    have hc' s k : ‖σ s k (star (x k))‖ ≤ ‖b‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (σ s k) _).trans ((norm_star _).trans_le (hn k))
    refine ⟨x, ‖b‖, ?_, hn, fun ξ ↦ tendsto_piLp fun s ↦ ?_, fun ξ ↦ tendsto_piLp fun s ↦ ?_⟩
    · filter_upwards [hx] with k hk
      rw [𝓛.arc_eq]
      exact hk
    · refine tendsto_apply_of_representatives (J s) (hJ s) (S := fun k ↦ σ s k (x k))
        (fun k ↦ hσ s k (x k)) (hc s) ?_
      simp only [𝓛.Λ_eq]
      exact (h s (ξ s)).1
    · refine tendsto_apply_of_representatives (J s) (hJ s) (S := fun k ↦ σ s k (star (x k)))
        (fun k ↦ hσ s k (star (x k))) (hc' s) ?_
      simp only [𝓛.Λ_eq]
      exact (h s (ξ s)).2
  obtain ⟨Z, hZ, h₁, h₂⟩ := (𝓛.loc s₀).exists_eventualSupport_of_representatives hA
    (isLocallyNormalFamily_diagonalOp hπ) (fun k ↦ sumRep fun s ↦ σ s k) (sumIsometry J) hrep I ha
  obtain ⟨Z, rfl⟩ := (𝓛.loc s₀).exists_diagonalOp_eq σ hZ
  classical
  refine ⟨Z, hZ, fun s ↦ ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩⟩
  · have h := congrArg (fun y : PiLp 2 G ↦ y s) (DFunLike.congr_fun h₁ (PiLp.single 2 s ξ))
    change Z s (J s (PiLp.single 2 s ξ s)) = J s (π s I a (PiLp.single 2 s ξ s)) at h
    rwa [PiLp.single_eq_same] at h
  · rw [diagonalOp_eq_blockDiag, blockDiag_adjoint] at h₂
    have h := congrArg (fun y : PiLp 2 G ↦ y s) (DFunLike.congr_fun h₂ (PiLp.single 2 s ξ))
    change adjoint (Z s) (J s (PiLp.single 2 s ξ s)) =
      J s (π s I (star a) (PiLp.single 2 s ξ s)) at h
    rwa [PiLp.single_eq_same, ((hπ s).rep I trivial).map_star I rfl a ha] at h

/-- The cell arc of a run of groups, on the ring of sites. -/
private theorem cellArc_groups {n s r a : ℕ} [NeZero n] [NeZero (n * s)] {j i : ℤ} (hr : 0 < r)
    (hrn : r < n) (ha : a = r * s) (hi : i = j * s) (h0 : 0 < a) (h1 : a < n * s) :
    cellArc (n * s) a (i : ZMod (n * s)) h0 h1 = cellArc n r (j : ZMod n) hr hrn := by
  subst ha hi
  exact cellArc_mul j hr hrn h0 h1

/-- The operators of an exterior limit move to the rings of sites: they become operators between
the rings at two punctures that intertwine the algebra of the arc. -/
private theorem SectorModel.exists_transfer (𝓛 : SectorModel Y Y' P F T W)
    (hζ : IsTwistMatching ζ spin) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C))
    (V : K o →L[ℂ] H) (hT : ∀ k ξ, (T o).T k ξ = F.T k (V ξ)) (s : ι) {I : ProperArc}
    {S : H →L[ℂ] K s} (hS : IsExteriorLimit (fun k ↦ spinWordBasis (F.n k) (F.d k)) F.T
      (T s).T I S) :
    ∃ (c : ℝ) (D : ∀ k, RingSpace (ζ o).obj.obj (ζ o).dual Y (W.size k) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k)), (∀ k, ‖D k‖ ≤ c) ∧
      (∀ᶠ k in atTop, ∀ y ∈ (𝓛.loc o).arc k I, stagePunctureProjection (ζ s) Y _ y ∘L D k =
        D k ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      ∀ ξ η, Tendsto (fun k ↦ ⟪(𝓛.tower s).Λ k ξ, D k ((𝓛.tower o).Λ k η)⟫_ℂ) atTop
        (𝓝 ⟪ξ, (S ∘L V) η⟫_ℂ) := by
  obtain ⟨O, hO, hsupp, hlim⟩ := hS
  obtain ⟨c, N, hc, hrun⟩ := I.exists_exterior_run
  let good (k : ℕ) (D : RingSpace (ζ o).obj.obj (ζ o).dual Y (W.size k) →L[ℂ]
      RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k)) : Prop :=
    (∀ y ∈ (𝓛.loc o).arc k I, stagePunctureProjection (ζ s) Y _ y ∘L D =
        D ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      adjoint (W.code spin k s) ∘L D ∘L W.code spin k o = O k
  have hgood : ∀ᶠ k in atTop, ∃ D, ‖D‖ ≤ 1 / c ∧ good k D := by
    filter_upwards [hsupp, (tendsto_n F).eventually_ge_atTop N]
      with k ⟨j', r', hr', hrn', hI', hb⟩ hN
    obtain ⟨j, r, hr, hrn, hcr, hsub, h, h', hI⟩ := hrun (F.n k) hN
    have hq : 0 < W.R k * W.m k := Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k)
    have : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    have hM : (F.n k - r) * (W.R k * W.m k) + W.R k * W.m k * r = W.size k := by
      rw [mul_comm _ r, ← add_mul, Nat.sub_add_cancel hrn.le]
    have hl : (F.n k - r) * (W.R k * W.m k) < W.size k := Nat.mul_lt_mul_of_pos_right h' hq
    obtain ⟨D, hn, hD, hDO⟩ := exists_markTransfer Y Y' hζ (two_pos.trans_le (W.two_le_R k))
      (isObjectCopies_idleLetters (W.isObjectCopies k)) ho s hr hrn hM j (O k)
      (hb.mono (hsub r' j' hr' hrn' (subset_closure.trans hI')))
    refine ⟨D, hn.trans ?_, fun y hy ↦ hD y ?_, hDO⟩
    · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      refine (mul_le_of_le_one_right (by positivity) (hO k)).trans ?_
      rw [div_le_div_iff₀ hr0 hc]
      linarith
    · rw [𝓛.arc_eq] at hy
      refine latticeArc_le_stageArc Y Y' hM _ (Nat.mul_pos h hq) hl ?_ hy
      rw [cellArc_groups h h' rfl (mul_comm _ _)]
      exact hI
  have hex (k : ℕ) : ∃ D, ‖D‖ ≤ 1 / c ∧ ((∃ D, ‖D‖ ≤ 1 / c ∧ good k D) → good k D) := by
    by_cases h : ∃ D, ‖D‖ ≤ 1 / c ∧ good k D
    · obtain ⟨D, hD, hD'⟩ := h
      exact ⟨D, hD, fun _ ↦ hD'⟩
    · exact ⟨0, norm_zero.trans_le (by positivity), fun h' ↦ absurd h' h⟩
  choose D hDn hDg using hex
  refine ⟨1 / c, D, hDn, hgood.mono fun k hk ↦ (hDg k hk).1, fun ξ η ↦ ?_⟩
  refine (hlim (V η) ξ).congr' (hgood.mono fun k hk ↦ ?_)
  simp only [𝓛.Λ_eq]
  rw [← hT, ← (hDg k hk).2]
  exact (adjoint_inner_right (W.code spin k s) _ _)

end helpers

set_option linter.unusedVariables false in
-- `hα` is part of the interface; the lower inclusion does not need it.
/-- **The lower inclusion.** For every proper arc `I` and every `a` in the algebra of `I` the family
`π s I a` is in the joint compression at `I`. No bound on the length of `I` and no Haag duality is
used. `module: sector-interval-algebras.contains` -/
theorem SectorModel.mem_jointCompression {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] {K : ι → Type w}
    [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {ζ : ι → Puncture C} {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}
    (𝓛 : SectorModel Y Y' P F T W) (hζ : IsTwistMatching ζ spin) (hA : A.IsInnerContinuous)
    (hπ : ∀ s, A.IsLocallyNormalFamily Set.univ (π s)) {G : ι → Type*}
    [∀ s, NormedAddCommGroup (G s)]
    [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
    {j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G s}
    {J : ∀ s, K s →ₗᵢ[ℂ] G s}
    {σ : ∀ s k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)}
    (hJ : ∀ s ξ, Tendsto (fun k ↦ j s k ((𝓛.tower s).Λ k ξ)) atTop (𝓝 (J s ξ)))
    (hσ : ∀ s k x ψ, σ s k x (j s k ψ) = j s k (stagePunctureProjection (ζ s) Y _ x ψ))
    (hα : ∀ s k x, σ s (k + 1) (𝓛.α k x) = σ s k x) (s₀ : ι) (I : ProperArc)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : (fun s ↦ π s I a) ∈ 𝓛.jointCompression s₀ J σ I := by
  obtain ⟨Z, hZ, h⟩ := 𝓛.exists_diagonalOp_mem hζ hA hπ hJ hσ s₀ I ha
  refine ⟨Z, hZ, fun s ↦ ⟨?_, ?_⟩⟩
  · ext1 η
    change Z s (J s (adjoint (J s).toContinuousLinearMap η)) =
      J s (adjoint (J s).toContinuousLinearMap (Z s η))
    rw [(h s).1, adjoint_apply_of_intertwines (J s) (h s).2]
  · ext1 ξ
    change _ = adjoint (J s).toContinuousLinearMap (Z s (J s ξ))
    rw [(h s).1, adjoint_apply_self]

/-- **The upper inclusion.** For an arc `I` shorter than the length `ℓ` of the exterior comparisons
every family in the joint compression at `I` is `π s I a` for one `a` in the algebra of `I`. The
upper inclusion uses Haag duality of the vacuum and the vacuum entry `o` of the list. The length `ℓ`
enters only through the exterior comparisons. `module: sector-interval-algebras.equal` -/
theorem SectorModel.exists_of_mem_jointCompression {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] {K : ι → Type w}
    [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {ζ : ι → Puncture C} {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}
    (𝓛 : SectorModel Y Y' P F T W) (hζ : IsTwistMatching ζ spin) (hA : A.IsInnerContinuous)
    (hπ : ∀ s, A.IsLocallyNormalFamily Set.univ (π s)) {G : ι → Type*}
    [∀ s, NormedAddCommGroup (G s)]
    [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
    {j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G s}
    {J : ∀ s, K s →ₗᵢ[ℂ] G s}
    {σ : ∀ s k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)}
    (hJ : ∀ s ξ, Tendsto (fun k ↦ j s k ((𝓛.tower s).Λ k ξ)) atTop (𝓝 (J s ξ)))
    (hσ : ∀ s k x ψ, σ s k x (j s k ψ) = j s k (stagePunctureProjection (ζ s) Y _ x ψ))
    (hα : ∀ s k x, σ s (k + 1) (𝓛.α k x) = σ s k x) (s₀ : ι) (I : ProperArc)
    (hHD : A.IsHaagDual) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (V : K o ≃ₗᵢ[ℂ] H)
    (hV : ∀ I, ∀ a ∈ A.algebras I, ∀ ξ, V (π o I a ξ) = a (V ξ))
    (hT : ∀ k ξ, (T o).T k ξ = F.T k (V ξ))
    {ℓ : ℝ} (hℓ : ∀ s, s ≠ o → F.HasExteriorComparison (π s) (T s).T ℓ) (hI : I.IsShorterThan ℓ)
    {B : ∀ s, K s →L[ℂ] K s} (hB : B ∈ 𝓛.jointCompression s₀ J σ I) :
    ∃ a ∈ A.algebras I, B = fun s ↦ π s I a := by
  obtain ⟨Z, hZ, hB⟩ := hB
  have hred s := reducing_rules (J s) (hB s).1 (hB s).2
  -- the candidate, from the vacuum entry
  let a : H →L[ℂ] H := V.toContinuousLinearEquiv.toContinuousLinearMap ∘L B o ∘L
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have haV (ξ) : a (V ξ) = V (B o ξ) := congrArg (fun η ↦ V (B o η)) (V.symm_apply_apply ξ)
  have ha : a ∈ A.algebras I := by
    rw [← I.compl_compl, hHD, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    obtain ⟨Z', hZ', h⟩ := 𝓛.exists_diagonalOp_mem hζ hA hπ hJ hσ s₀ I.compl hb
    have hcomm := (𝓛.loc s₀).commute_eventualSupport (fun k ↦ sumRep fun s ↦ σ s k)
      (fun k l h x ↦ congrArg diagonalOp
        (funext fun s ↦ (𝓛.obs s₀).apply_carry (σ s) (hα s) h x)) I.disjoint_compl _ hZ _ hZ'
    classical
    have hZZ (φ : G o) : Z o (Z' o φ) = Z' o (Z o φ) := by
      have := congrArg (fun y : PiLp 2 G ↦ y o) (DFunLike.congr_fun hcomm (PiLp.single 2 o φ))
      change Z o (Z' o (PiLp.single 2 o φ o)) = Z' o (Z o (PiLp.single 2 o φ o)) at this
      rwa [PiLp.single_eq_same] at this
    have hBb (ξ : K o) : B o (π o I.compl b ξ) = π o I.compl b (B o ξ) := by
      rw [← adjoint_apply_self (J o) (B o _), ← (hred o).1, ← (h o).1, hZZ, (hred o).1,
        adjoint_apply_of_intertwines (J o) (h o).2, adjoint_apply_self]
    ext1 η
    obtain ⟨ξ, rfl⟩ := V.surjective η
    change b (a (V ξ)) = a (b (V ξ))
    rw [haV, ← hV _ b hb, ← hV _ b hb, haV, hBb]
  refine ⟨a, ha, funext fun s ↦ ?_⟩
  by_cases hs : s = o
  · subst hs
    ext1 ξ
    exact V.injective (by rw [hV I a ha, haV])
  -- the other sectors agree with it on the ranges of the exterior limits
  refine ext_on (hℓ s hs I hI) ?_
  rintro _ ⟨S, ξ, hS, hSa, rfl⟩
  obtain ⟨c, D, hDc, hD, hlim⟩ := 𝓛.exists_transfer hζ ho
    V.toContinuousLinearEquiv.toContinuousLinearMap hT s hS
  obtain ⟨X', hX', hX⟩ := (𝓛.loc s₀).exists_intertwining_block σ hα I (hσ o) (hσ s) (hJ o) (hJ s)
    hDc (hD.mono fun k hk y hy ↦ hk y (by rw [𝓛.arc_eq] at hy ⊢; exact hy)) hlim
  have hXS (η : K o) : adjoint (J s).toContinuousLinearMap (X' (J o η)) = S (V η) :=
    ext_inner_left ℂ fun ξ ↦ by rw [adjoint_inner_right]; exact hX ξ η
  obtain ⟨η, rfl⟩ := V.surjective ξ
  calc B s (S (V η)) = S (V (B o η)) := by
        rw [← hXS, ← (hred s).2, hX' Z hZ, (hred o).1, hXS]
    _ = π s I a (S (V η)) := by
        rw [← haV]
        exact (DFunLike.congr_fun (hSa a ha) (V η)).symm

end CategoryTheory.Center
