/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Stage comparisons

A scaling limit compares a family of Hilbert spaces `H i`, the stages, with one limit space `𝓗`,
along a filter `l`. The comparison maps `Λ i : 𝓗 →L[ℂ] H i` are contractions that preserve norms
in the limit.

## Main definitions

* `CftAnyons.StageComparison`: the comparison maps alone.
* `CftAnyons.StageEmbedding`: a comparison whose maps are adjoint to isometries `J i : H i → 𝓗`.
* `CftAnyons.StageComparison.Lifts`: linear maps from a dense domain into the stages that agree
  with the comparison maps in the limit.
* `CftAnyons.StageTower`: a comparison over `ℕ` by partial isometries with increasing initial
  projections, and isometries from each stage to the next with summable errors.
* `CftAnyons.StageTower.Observables`: C⋆-algebras represented on the stages of a tower.

## Main results

* `CftAnyons.StageComparison.tendsto_norm_iff_tendsto_adjoint_comp_self`: for contractions between
  Hilbert spaces the norm condition says that `(Λ i)† ∘L Λ i` tends strongly to the identity.
* `CftAnyons.StageEmbedding.existsUnique_of_tendsto`: isometries `J i` with `J i ∘L (J i)† → 1`
  strongly are the same as a stage embedding.
* `CftAnyons.StageEmbedding.forall_tendsto_lift_iff`: for an embedding, maps `lift i` are lifts if
  and only if `J i (lift i ξ)` tends to `ξ`.
* `CftAnyons.StageTower.exists_of_exact`: an exact inductive system of isometries is a stage tower
  whose errors vanish.
-/

@[expose] public section

open Filter
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons

variable {ι : Type*} {l : Filter ι}

section Defs

/-- A stage comparison: contractions `Λ i` from the limit space `𝓗` into the stages `H i` with
`‖Λ i ξ‖ → ‖ξ‖` along `l` for every `ξ`. `db: stage-comparison` -/
structure StageComparison (l : Filter ι) (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (𝓗 : Type*) [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] where
  /-- The comparison map of stage `i`. -/
  Λ : ∀ i, 𝓗 →L[ℂ] H i
  /-- The comparison maps are contractions. -/
  norm_le_one : ∀ i, ‖Λ i‖ ≤ 1
  /-- The comparison maps preserve norms in the limit. -/
  tendsto_norm : ∀ ξ, Tendsto (fun i ↦ ‖Λ i ξ‖) l (𝓝 ‖ξ‖)

/-- A stage embedding: a stage comparison with isometries `J i : H i → 𝓗` to which the comparison
maps are adjoint. `db: stage-embedding` -/
structure StageEmbedding (l : Filter ι) (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (𝓗 : Type*) [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] extends StageComparison l H 𝓗 where
  /-- The isometric embedding of stage `i` into the limit space. -/
  J : ∀ i, H i →ₗᵢ[ℂ] 𝓗
  /-- The comparison map is the adjoint of the embedding. -/
  inner_Λ_left : ∀ i ξ x, ⟪Λ i ξ, x⟫_ℂ = ⟪ξ, J i x⟫_ℂ

/-- Lifts of a dense domain: linear maps from a dense subspace `dom` of the limit space into the
stages that agree with the comparison maps in the limit. They need not be bounded.
`db: domain-lifts` -/
structure StageComparison.Lifts {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] (S : StageComparison l H 𝓗) where
  /-- The dense domain. -/
  dom : Submodule ℂ 𝓗
  /-- The domain is dense. -/
  dense_dom : Dense (dom : Set 𝓗)
  /-- The lift of stage `i`. -/
  lift : ∀ i, dom →ₗ[ℂ] H i
  /-- The lifts agree with the comparison maps in the limit. -/
  tendsto_norm_sub : ∀ ξ : dom, Tendsto (fun i ↦ ‖lift i ξ - S.Λ i ξ‖) l (𝓝 0)

/-- A stage tower: a stage comparison along `ℕ` between Hilbert spaces by partial isometries with
increasing initial projections `(Λ k)† ∘L Λ k`, and isometries `V k` from each stage to the next
that intertwine the comparison maps up to a summable error. `db: stage-tower` -/
structure StageTower (H : ℕ → Type*) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)] (𝓗 : Type*)
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    extends StageComparison atTop H 𝓗 where
  /-- The comparison maps are partial isometries. -/
  comp_adjoint_comp_self : ∀ k, Λ k ∘L (Λ k)† ∘L Λ k = Λ k
  /-- The initial projections increase. -/
  proj_comp_proj_of_le : ∀ ⦃k l⦄, k ≤ l →
    ((Λ l)† ∘L Λ l) ∘L ((Λ k)† ∘L Λ k) = (Λ k)† ∘L Λ k
  /-- The isometry from stage `k` to stage `k + 1`. -/
  V : ∀ k, H k →ₗᵢ[ℂ] H (k + 1)
  /-- The intertwining errors are summable. -/
  summable_norm_sub : Summable fun k ↦
    ‖(V k).toContinuousLinearMap ∘L Λ k - Λ (k + 1) ∘L ((Λ k)† ∘L Λ k)‖

/-- An observable tower over a stage tower: unital C⋆-algebras `𝔄 k` with unital injective
⋆-homomorphisms `α k : 𝔄 k → 𝔄 (k + 1)` and unital representations `π k` on the stages that the
isometries `V k` intertwine. Neither faithfulness nor surjectivity of `π k` is assumed.
`db: observable-tower` -/
structure StageTower.Observables {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)] {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (T : StageTower H 𝓗) where
  /-- The algebra of stage `k`. -/
  𝔄 : ℕ → Type*
  /-- The algebras are unital C⋆-algebras. -/
  [instCStarAlgebra : ∀ k, CStarAlgebra (𝔄 k)]
  /-- The inclusion of the algebra of stage `k` into the next. -/
  α : ∀ k, 𝔄 k →⋆ₐ[ℂ] 𝔄 (k + 1)
  /-- The inclusions are injective. -/
  injective_α : ∀ k, Function.Injective (α k)
  /-- The representation of the algebra of stage `k` on that stage. -/
  π : ∀ k, 𝔄 k →⋆ₐ[ℂ] (H k →L[ℂ] H k)
  /-- The isometries `V k` intertwine the representations. -/
  π_α_comp_V : ∀ k a, π (k + 1) (α k a) ∘L (T.V k).toContinuousLinearMap =
    (T.V k).toContinuousLinearMap ∘L π k a

attribute [instance] StageTower.Observables.instCStarAlgebra

end Defs

/-- Vectors `y i` converge to `ξ` if their distance to `ξ` is controlled by the defect of norms
`‖ξ‖ ^ 2 - r i ^ 2` with `r i → ‖ξ‖`. -/
private theorem tendsto_of_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] {y : ι → E}
    {r : ι → ℝ} {ξ : E} (hr : Tendsto r l (𝓝 ‖ξ‖)) (h : ∀ i, ‖ξ - y i‖ ^ 2 ≤ ‖ξ‖ ^ 2 - r i ^ 2) :
    Tendsto y l (𝓝 ξ) := by
  have h0 : Tendsto (fun i ↦ ‖ξ - y i‖ ^ 2) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) h <|
      sub_self (‖ξ‖ ^ 2) ▸ (hr.pow 2).const_sub (‖ξ‖ ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using h0.sqrt

variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

namespace StageComparison

/-- The comparison maps do not increase norms. `db: stage-comparison` -/
theorem norm_Λ_apply_le (S : StageComparison l H 𝓗) (i : ι) (ξ : 𝓗) : ‖S.Λ i ξ‖ ≤ ‖ξ‖ := by
  simpa using (S.Λ i).le_of_opNorm_le (S.norm_le_one i) ξ

/-- Contractions `Λ i` between Hilbert spaces satisfy `‖Λ i ξ‖ → ‖ξ‖` for every `ξ` if and only if
`(Λ i)† ∘L Λ i` tends strongly to the identity. `db: stage-comparison` -/
theorem tendsto_norm_iff_tendsto_adjoint_comp_self [∀ i, CompleteSpace (H i)] [CompleteSpace 𝓗]
    {Λ : ∀ i, 𝓗 →L[ℂ] H i} (hΛ : ∀ i, ‖Λ i‖ ≤ 1) :
    (∀ ξ, Tendsto (fun i ↦ ‖Λ i ξ‖) l (𝓝 ‖ξ‖)) ↔
      ∀ ξ, Tendsto (fun i ↦ ((Λ i)† ∘L Λ i) ξ) l (𝓝 ξ) := by
  refine ⟨fun h ξ ↦ tendsto_of_norm_sub_sq_le (h ξ) fun i ↦ ?_, fun h ξ ↦ ?_⟩
  · have h1 : ‖((Λ i)† ∘L Λ i) ξ‖ ≤ ‖Λ i ξ‖ := by
      simpa using ((Λ i)†).le_of_opNorm_le ((LinearIsometryEquiv.norm_map _ _).trans_le (hΛ i))
        (Λ i ξ)
    rw [@norm_sub_sq ℂ, ← (Λ i).apply_norm_sq_eq_inner_adjoint_right]
    nlinarith [norm_nonneg (((Λ i)† ∘L Λ i) ξ)]
  · have h1 : Tendsto (fun i ↦ ‖Λ i ξ‖ ^ 2) l (𝓝 (‖ξ‖ ^ 2)) := by
      simp_rw [(Λ _).apply_norm_sq_eq_inner_adjoint_right, ← @inner_self_eq_norm_sq ℂ]
      exact (RCLike.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (h ξ))
    simpa using h1.sqrt

/-- The initial operators `(Λ i)† ∘L Λ i` of a stage comparison between Hilbert spaces tend strongly
to the identity. `db: stage-comparison` -/
theorem tendsto_adjoint_comp_self [∀ i, CompleteSpace (H i)] [CompleteSpace 𝓗]
    (S : StageComparison l H 𝓗) (ξ : 𝓗) :
    Tendsto (fun i ↦ ((S.Λ i)† ∘L S.Λ i) ξ) l (𝓝 ξ) :=
  (tendsto_norm_iff_tendsto_adjoint_comp_self S.norm_le_one).1 S.tendsto_norm ξ

end StageComparison

namespace StageEmbedding

variable (S : StageEmbedding l H 𝓗)

/-- The comparison map is a left inverse of the embedding. `db: stage-embedding` -/
@[simp]
theorem Λ_J_apply (i : ι) (x : H i) : S.Λ i (S.J i x) = x :=
  ext_inner_right ℂ fun y ↦ by rw [S.inner_Λ_left, LinearIsometry.inner_map_map]

/-- The comparison map is the adjoint of the embedding. `db: stage-embedding` -/
theorem Λ_eq_adjoint [∀ i, CompleteSpace (H i)] [CompleteSpace 𝓗] (i : ι) :
    S.Λ i = (S.J i).toContinuousLinearMap† :=
  (ContinuousLinearMap.eq_adjoint_iff _ _).2 (S.inner_Λ_left i)

/-- The range projections of a stage embedding tend strongly to the identity.
`db: stage-embedding` -/
theorem tendsto_J_Λ (ξ : 𝓗) : Tendsto (fun i ↦ S.J i (S.Λ i ξ)) l (𝓝 ξ) := by
  refine tendsto_of_norm_sub_sq_le (S.tendsto_norm ξ) fun i ↦ le_of_eq ?_
  rw [@norm_sub_sq ℂ, ← S.inner_Λ_left, inner_self_eq_norm_sq, LinearIsometry.norm_map]
  ring

/-- For a stage embedding, vectors `x i` of the stages approach `Λ i ξ` if and only if `J i (x i)`
tends to `ξ`. `db: stage-embedding` -/
theorem tendsto_norm_sub_Λ_iff {x : ∀ i, H i} {ξ : 𝓗} :
    Tendsto (fun i ↦ ‖x i - S.Λ i ξ‖) l (𝓝 0) ↔ Tendsto (fun i ↦ S.J i (x i)) l (𝓝 ξ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Tendsto (fun i ↦ S.J i (x i - S.Λ i ξ)) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [LinearIsometry.norm_map] using h)
    simpa using h1.add (S.tendsto_J_Λ ξ)
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 h)
    simpa using S.norm_Λ_apply_le i (S.J i (x i) - ξ)

/-- For a stage embedding, linear maps from a domain into the stages agree with the comparison maps
in the limit if and only if `J i (lift i ξ)` tends to `ξ`. `db: domain-lifts` -/
theorem forall_tendsto_lift_iff {dom : Submodule ℂ 𝓗} {lift : ∀ i, dom →ₗ[ℂ] H i} :
    (∀ ξ : dom, Tendsto (fun i ↦ ‖lift i ξ - S.Λ i ξ‖) l (𝓝 0)) ↔
      ∀ ξ : dom, Tendsto (fun i ↦ S.J i (lift i ξ)) l (𝓝 (ξ : 𝓗)) :=
  forall_congr' fun _ ↦ S.tendsto_norm_sub_Λ_iff

/-- The embedded lifts of a vector of the domain tend to that vector. `db: domain-lifts` -/
theorem tendsto_J_lift (L : S.Lifts) (ξ : L.dom) :
    Tendsto (fun i ↦ S.J i (L.lift i ξ)) l (𝓝 (ξ : 𝓗)) :=
  S.tendsto_norm_sub_Λ_iff.1 (L.tendsto_norm_sub ξ)

section Constructor

variable [∀ i, CompleteSpace (H i)] [CompleteSpace 𝓗]

/-- The stage embedding of isometries `J i` with `J i ∘L (J i)† → 1` strongly. Its comparison maps
are the adjoints. `db: stage-embedding-of-isometries` -/
noncomputable def ofTendsto (J : ∀ i, H i →ₗᵢ[ℂ] 𝓗)
    (hJ : ∀ ξ, Tendsto (fun i ↦ J i (((J i).toContinuousLinearMap†) ξ)) l (𝓝 ξ)) :
    StageEmbedding l H 𝓗 where
  Λ i := (J i).toContinuousLinearMap†
  norm_le_one i := (LinearIsometryEquiv.norm_map _ _).trans_le (J i).norm_toContinuousLinearMap_le
  tendsto_norm ξ := by simpa only [LinearIsometry.norm_map] using (hJ ξ).norm
  J := J
  inner_Λ_left i ξ x := (J i).toContinuousLinearMap.adjoint_inner_left x ξ

/-- Isometries `J i` of Hilbert spaces with `J i ∘L (J i)† → 1` strongly are the embeddings of
exactly one stage embedding. Its comparison maps are the adjoints, by `StageEmbedding.Λ_eq_adjoint`.
`db: stage-embedding` -/
theorem existsUnique_of_tendsto (J : ∀ i, H i →ₗᵢ[ℂ] 𝓗)
    (hJ : ∀ ξ, Tendsto (fun i ↦ J i (((J i).toContinuousLinearMap†) ξ)) l (𝓝 ξ)) :
    ∃! S : StageEmbedding l H 𝓗, S.J = J := by
  refine ⟨ofTendsto J hJ, rfl, fun S hS ↦ ?_⟩
  have hΛ : S.Λ = (ofTendsto J hJ).Λ := funext fun i ↦ by rw [S.Λ_eq_adjoint, hS]; rfl
  obtain ⟨⟨Λ, _, _⟩, J', _⟩ := S
  obtain rfl : J' = J := hS
  obtain rfl : Λ = _ := hΛ
  rfl

end Constructor

end StageEmbedding

namespace StageTower

variable {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
  [∀ k, CompleteSpace (H k)] [CompleteSpace 𝓗]

/-- An exact inductive system of isometries, `J (k + 1) ∘ V k = J k`, with `J k ∘L (J k)† → 1`
strongly is a stage tower with comparison maps `(J k)†` whose errors vanish. `db: stage-tower` -/
theorem exists_of_exact (J : ∀ k, H k →ₗᵢ[ℂ] 𝓗) (V : ∀ k, H k →ₗᵢ[ℂ] H (k + 1))
    (hJ : ∀ ξ, Tendsto (fun k ↦ J k (((J k).toContinuousLinearMap†) ξ)) atTop (𝓝 ξ))
    (hV : ∀ k, (J (k + 1)).comp (V k) = J k) :
    ∃ T : StageTower H 𝓗, (∀ k, T.Λ k = (J k).toContinuousLinearMap†) ∧ T.V = V ∧
      ∀ k, (T.V k).toContinuousLinearMap ∘L T.Λ k =
        T.Λ (k + 1) ∘L ((T.Λ k)† ∘L T.Λ k) := by
  obtain ⟨S, rfl, -⟩ := StageEmbedding.existsUnique_of_tendsto J hJ
  have hV' (k x) : S.J (k + 1) (V k x) = S.J k x := DFunLike.congr_fun (hV k) x
  have hP (k x) : ((S.Λ k)†) x = S.J k x := by simp [S.Λ_eq_adjoint]
  have hrange {k m : ℕ} (hkm : k ≤ m) (x : H k) : ∃ y, S.J m y = S.J k x := by
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨x, rfl⟩
    | succ m _ ih => obtain ⟨y, hy⟩ := ih; exact ⟨V m y, (hV' m y).trans hy⟩
  have herr (k) : (V k).toContinuousLinearMap ∘L S.Λ k =
      S.Λ (k + 1) ∘L ((S.Λ k)† ∘L S.Λ k) := by
    ext ξ
    simpa [hV', hP] using (S.Λ_J_apply (k + 1) (V k (S.Λ k ξ))).symm
  refine ⟨{ S.toStageComparison with
    V := V
    comp_adjoint_comp_self := fun k ↦ by ext ξ; simp [hP]
    proj_comp_proj_of_le := fun k m hkm ↦ ?_
    summable_norm_sub := by simp [herr] }, S.Λ_eq_adjoint, rfl, herr⟩
  ext ξ
  obtain ⟨y, hy⟩ := hrange hkm (S.Λ k ξ)
  simp [hP, ← hy]

end StageTower

end CftAnyons
