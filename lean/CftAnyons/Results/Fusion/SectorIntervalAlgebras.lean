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
