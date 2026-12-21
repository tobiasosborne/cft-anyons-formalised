/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.CircleNet
public import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Local observable towers

Stage observable algebras carry subalgebras indexed by proper circle arcs.
The carried maps track stage observables, and the composite isometries track state vectors.
Local representatives compare the stage algebras with a circle net, while eventual inner
supports generate a von Neumann algebra in a supplied representation.
-/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace Pointwise

namespace CftAnyons

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

namespace StageTower

/-- The composite of the stage isometries from stage `k` to stage `l`.
`db: stage-composite-isometry` -/
noncomputable def stageIsometry (T : StageTower K 𝓗) {k l : ℕ} (h : k ≤ l) : K k →ₗᵢ[ℂ] K l :=
  Nat.leRecOn h (fun {n} f ↦ (T.V n).comp f) LinearIsometry.id

/-- The composite stage isometry at a single stage is the identity.
`db: stage-composite-isometry` -/
theorem stageIsometry_refl (T : StageTower K 𝓗) (k : ℕ) (h : k ≤ k) :
    T.stageIsometry h = LinearIsometry.id :=
  Nat.leRecOn_self _

/-- Extending the target by one stage postcomposes the composite isometry with the stage step.
`db: stage-composite-isometry` -/
theorem stageIsometry_succ (T : StageTower K 𝓗) {k l : ℕ} (h : k ≤ l) :
    T.stageIsometry (Nat.le_succ_of_le h) = (T.V l).comp (T.stageIsometry h) :=
  Nat.leRecOn_succ h _

namespace Observables

variable {T : StageTower K 𝓗} (O : T.Observables)

/-- The carried map `α_{l,k} : 𝔄 k → 𝔄 l` for `k ≤ l`, the composite of the inclusions
`α k, …, α (l - 1)`; the identity for `k = l`. `db: observable-carry` -/
noncomputable def carry {k l : ℕ} (h : k ≤ l) : O.𝔄 k →⋆ₐ[ℂ] O.𝔄 l :=
  Nat.leRecOn h (fun {n} f ↦ (O.α n).comp f) (StarAlgHom.id ℂ (O.𝔄 k))

/-- The carried map at a single stage is the identity. `db: observable-carry` -/
@[simp]
theorem carry_refl (k : ℕ) (h : k ≤ k) :
    O.carry h = StarAlgHom.id ℂ (O.𝔄 k) :=
  Nat.leRecOn_self _

/-- Extending the target by one stage postcomposes the carried map with the inclusion.
`db: observable-carry` -/
theorem carry_succ {k l : ℕ} (h : k ≤ l) :
    O.carry (Nat.le_succ_of_le h) = (O.α l).comp (O.carry h) :=
  Nat.leRecOn_succ h _

/-- The carried map to the next stage is the stage inclusion. `db: observable-carry` -/
@[simp]
theorem carry_one_step (k : ℕ) :
    O.carry (Nat.le_succ k) = O.α k := by
  rw [O.carry_succ (Nat.le_refl k), O.carry_refl, StarAlgHom.comp_id]

/-- Carrying through an intermediate stage agrees with carrying directly. `db: observable-carry` -/
theorem carry_trans {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    O.carry (hkl.trans hlm) = (O.carry hlm).comp (O.carry hkl) := by
  induction m, hlm using Nat.le_induction with
  | base => rw [O.carry_refl, StarAlgHom.id_comp]
  | succ m hlm ih =>
    rw [O.carry_succ (hkl.trans hlm), O.carry_succ hlm, ih, StarAlgHom.comp_assoc]

/-- Every carried map is injective. `db: observable-carry` -/
theorem injective_carry {k l : ℕ} (h : k ≤ l) : Function.Injective (O.carry h) := by
  induction l, h using Nat.le_induction with
  | base => rw [O.carry_refl]; exact Function.injective_id
  | succ l h ih =>
    rw [O.carry_succ h]
    exact (O.injective_α l).comp ih

/-- The carried map intertwines the stage representations along the composite isometry.
`db: observable-carry` -/
theorem π_carry_stageIsometry {k l : ℕ} (h : k ≤ l) (a : O.𝔄 k) (v : K k) :
    O.π l (O.carry h a) (T.stageIsometry h v) =
      T.stageIsometry h (O.π k a v) := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [O.carry_refl, T.stageIsometry_refl]
    rfl
  | succ l h ih =>
    rw [O.carry_succ h, T.stageIsometry_succ h]
    change O.π (l + 1) (O.α l (O.carry h a)) (T.V l (T.stageIsometry h v)) =
      T.V l (T.stageIsometry h (O.π k a v))
    rw [← ih]
    exact DFunLike.congr_fun (O.π_α_comp_V l (O.carry h a)) (T.stageIsometry h v)

/-- A family compatible with the stage inclusions is compatible with every carried map.
`db: observable-carry` -/
theorem apply_carry (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a, σ (k + 1) (O.α k a) = σ k a) {k l : ℕ} (h : k ≤ l) (x : O.𝔄 k) :
    σ l (O.carry h x) = σ k x := by
  induction l, h using Nat.le_induction with
  | base => rw [O.carry_refl]; rfl
  | succ l h ih => rw [O.carry_succ h, StarAlgHom.comp_apply, hσ, ih]

/-- A local observable tower: for every stage and proper arc a ⋆-subalgebra of the stage algebra
(the elements supported in the arc), monotone in the arc, commuting for disjoint arcs, and
eventually angularly local: for `I ⋐ J`, from some stage on every element supported in `I` is
carried into elements supported in `J` at all later stages. `db: local-observable-tower` -/
structure Local where
  /-- The subalgebra of stage `k` supported in the arc `I`. -/
  arc : ∀ k, ProperArc → StarSubalgebra ℂ (O.𝔄 k)
  /-- Isotony. -/
  arc_mono : ∀ k ⦃I J : ProperArc⦄, I ≤ J → arc k I ≤ arc k J
  /-- Locality. -/
  commute : ∀ k ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
    ∀ x ∈ arc k I, ∀ y ∈ arc k J, Commute x y
  /-- Eventual angular locality. -/
  eventually_carry_mem : ∀ ⦃I J : ProperArc⦄, I.CompactlyInside J → ∀ᶠ k in atTop,
    ∀ l (h : k ≤ l), ∀ x ∈ arc k I, O.carry h x ∈ arc l J

namespace Local

variable {O} (L : O.Local)

/-- Local representatives (L42 (2)): every element `a` of the net algebra of `I₀`, `I₀ ⋐ I`, has
representatives `x k` eventually supported in `I`, bounded in norm, with
`π k (x k) (Λ k ξ) - Λ k (a ξ) → 0` and the same for the adjoints. `db: local-representatives` -/
def Represents (A : CircleNet 𝓗) : Prop :=
  ∀ ⦃I₀ I : ProperArc⦄, I₀.CompactlyInside I → ∀ a ∈ A.algebras I₀,
    ∃ (x : ∀ k, O.𝔄 k) (C : ℝ), (∀ᶠ k in atTop, x k ∈ L.arc k I) ∧ (∀ k, ‖x k‖ ≤ C) ∧
      (∀ ξ, Tendsto (fun k ↦ ‖O.π k (x k) (T.Λ k ξ) - T.Λ k (a ξ)‖) atTop (𝓝 0)) ∧
      ∀ ξ, Tendsto (fun k ↦ ‖O.π k (star (x k)) (T.Λ k ξ) - T.Λ k ((a†) ξ)‖) atTop (𝓝 0)

/-- The algebra `𝓜(I)` of eventual inner supports: the bicommutant of the operators `σ k x` of the
stage elements `x` whose carried images are eventually supported in one arc compactly inside `I`.
`db: eventual-support-algebra` -/
noncomputable def eventualSupport (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (I : ProperArc) : VonNeumannAlgebra G :=
  let S : Set (G →L[ℂ] G) := {X | ∃ (k : ℕ) (x : O.𝔄 k) (J : ProperArc),
    J.CompactlyInside I ∧ (∀ᶠ l in atTop, ∀ h : k ≤ l, O.carry h x ∈ L.arc l J) ∧ σ k x = X}
  let B := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (G →L[ℂ] G))
  have hB : (B : Set (G →L[ℂ] G)) = (S ∪ star S).centralizer.centralizer :=
    StarSubalgebra.coe_centralizer_centralizer ℂ S
  ⟨B, by
    change (B : Set (G →L[ℂ] G)).centralizer.centralizer = ↑B
    rw [hB, Set.centralizer_centralizer_centralizer]⟩

/-- The carrier of the eventual support algebra is the bicommutant of the supported operators.
`db: eventual-support-algebra` -/
theorem coe_eventualSupport (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) (I : ProperArc) :
    (L.eventualSupport σ I : Set (G →L[ℂ] G)) =
      Set.centralizer (Set.centralizer {X | ∃ (k : ℕ) (x : O.𝔄 k) (J : ProperArc),
        J.CompactlyInside I ∧ (∀ᶠ l in atTop, ∀ h : k ≤ l, O.carry h x ∈ L.arc l J) ∧
        σ k x = X}) := by
  let S : Set (G →L[ℂ] G) := {X | ∃ (k : ℕ) (x : O.𝔄 k) (J : ProperArc),
    J.CompactlyInside I ∧ (∀ᶠ l in atTop, ∀ h : k ≤ l, O.carry h x ∈ L.arc l J) ∧ σ k x = X}
  have hs : star S ⊆ S := by
    intro X hX
    rw [← Set.image_star] at hX
    obtain ⟨_, ⟨k, x, J, hJI, hmem, rfl⟩, rfl⟩ := hX
    refine ⟨k, star x, J, hJI, hmem.mono fun l hl h ↦ ?_, map_star _ _⟩
    rw [map_star]
    exact star_mem (hl h)
  change (↑(StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S :
    Set (G →L[ℂ] G))) : Set (G →L[ℂ] G)) = S.centralizer.centralizer
  rw [StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.mpr hs]

end Local

/-- The scalars at every stage. `db: scalar-observable-tower` -/
noncomputable def scalars (T : StageTower K 𝓗) : T.Observables where
  𝔄 _ := ℂ
  α _ := StarAlgHom.id ℂ ℂ
  injective_α _ := Function.injective_id
  π k := StarAlgHom.ofId ℂ (K k →L[ℂ] K k)
  π_α_comp_V k a := by ext; simp [Algebra.algebraMap_eq_smul_one]

/-- Every arc carries the entire scalar algebra. `db: scalar-local-tower` -/
noncomputable def scalarsLocal (T : StageTower K 𝓗) : (scalars T).Local where
  arc _ _ := ⊤
  arc_mono _ _ _ _ := le_rfl
  commute _ _ _ _ x _ y _ := Commute.all (S := ℂ) x y
  eventually_carry_mem _ _ _ := Eventually.of_forall fun _ _ _ _ _ ↦ StarSubalgebra.mem_top

/-- The scalar tower represents the net of scalar algebras, by the scalars themselves.
`db: scalar-local-tower` -/
theorem represents_scalarsLocal (T : StageTower K 𝓗) (A : CircleNet 𝓗)
    (hA : ∀ I, ∀ a ∈ A.algebras I, ∃ c : ℂ, a = c • 1) : (scalarsLocal T).Represents A := by
  intro I₀ I _ a ha
  obtain ⟨c, rfl⟩ := hA I₀ a ha
  refine ⟨fun _ ↦ c, ‖c‖, Eventually.of_forall fun _ ↦ StarSubalgebra.mem_top,
    fun _ ↦ le_rfl, ?_, ?_⟩
  · intro ξ
    have : ∀ k, (scalars T).π k c = c • (1 : K k →L[ℂ] K k) := fun k ↦
      Algebra.algebraMap_eq_smul_one c
    simp [this]
  · intro ξ
    have : ∀ k, (scalars T).π k (star c) = star c • (1 : K k →L[ℂ] K k) := fun k ↦
      Algebra.algebraMap_eq_smul_one (star c)
    have h1 : ((c • (1 : 𝓗 →L[ℂ] 𝓗))†) = star c • (1 : 𝓗 →L[ℂ] 𝓗) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
    simp [this, h1]

example (T : StageTower K ℂ) : (scalarsLocal T).Represents trivialCircleNet := by
  apply represents_scalarsLocal
  intro I a ha
  refine ⟨a 1, ?_⟩
  ext
  simp

end Observables

section TwoSites

open Matrix
open scoped Kronecker

private abbrev TwoSiteSpace := EuclideanSpace ℂ (Fin 2 × Fin 2)

private noncomputable def twoSiteTower : StageTower (fun _ ↦ TwoSiteSpace) TwoSiteSpace where
  Λ _ := 1
  norm_le_one _ := ContinuousLinearMap.norm_id_le
  tendsto_norm _ := by simpa only [one_apply_eq_self] using tendsto_const_nhds
  comp_adjoint_comp_self _ := by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  proj_comp_proj_of_le _ := by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  V _ := LinearIsometry.id
  summable_norm_sub := by simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

private noncomputable abbrev twoSiteObservables : twoSiteTower.Observables where
  𝔄 _ := TwoSiteSpace →L[ℂ] TwoSiteSpace
  instCStarAlgebra _ := inferInstance
  α _ := StarAlgHom.id ℂ _
  injective_α _ := Function.injective_id
  π _ := StarAlgHom.id ℂ _
  π_α_comp_V _ _ := by ext; rfl

private noncomputable def matrixOperator :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃ₐ[ℂ] (TwoSiteSpace →L[ℂ] TwoSiteSpace) :=
  (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 2 × Fin 2) ℂ).toBasis).trans
    (Module.End.toContinuousLinearMap (𝕜 := ℂ) TwoSiteSpace)

private theorem matrixOperator_conjTranspose (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixOperator Mᴴ = star (matrixOperator M) := by
  apply (Module.End.toContinuousLinearMap (𝕜 := ℂ) TwoSiteSpace).symm.injective
  change (matrixOperator Mᴴ).toLinearMap = (star (matrixOperator M)).toLinearMap
  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_toLinearMap]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint M

private noncomputable def siteMatrix (i : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if i then 1 ⊗ₖ M else M ⊗ₖ 1

private theorem siteMatrix_conjTranspose (i : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteMatrix i M)ᴴ = siteMatrix i Mᴴ := by
  cases i <;> simp [siteMatrix, Matrix.conjTranspose_kronecker]

private theorem siteMatrix_commute {i j : Bool} (h : i ≠ j) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteMatrix i M) (siteMatrix j N) := by
  have leftRight (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      Commute (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (1 ⊗ₖ B) := by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  cases i <;> cases j
  · contradiction
  · exact leftRight M N
  · exact (leftRight N M).symm
  · contradiction

private def markedPoint (i : Bool) : OnePoint ℝ := ((if i then 2 else 0 : ℝ) : OnePoint ℝ)

private def siteGenerators (I : ProperArc) : Set (TwoSiteSpace →L[ℂ] TwoSiteSpace) :=
  {X | ∃ (i : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ),
    markedPoint i ∈ (I : Set (OnePoint ℝ)) ∧ matrixOperator (siteMatrix i M) = X}

private theorem siteGenerators_mono {I J : ProperArc} (h : I ≤ J) :
    siteGenerators I ⊆ siteGenerators J := by
  rintro _ ⟨i, M, hi, rfl⟩
  exact ⟨i, M, h hi, rfl⟩

private theorem siteGenerators_star {I : ProperArc} {X : TwoSiteSpace →L[ℂ] TwoSiteSpace}
    (hX : X ∈ siteGenerators I) : star X ∈ siteGenerators I := by
  obtain ⟨i, M, hi, rfl⟩ := hX
  exact ⟨i, Mᴴ, hi, by rw [← siteMatrix_conjTranspose, matrixOperator_conjTranspose]⟩

private theorem siteAdjoin_le_centralizer {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ))) :
    StarAlgebra.adjoin ℂ (siteGenerators I) ≤ StarSubalgebra.centralizer ℂ (siteGenerators J) := by
  have comm {X Y} (hX : X ∈ siteGenerators I) (hY : Y ∈ siteGenerators J) : Commute Y X := by
    obtain ⟨i, M, hi, rfl⟩ := hX
    obtain ⟨j, N, hj, rfl⟩ := hY
    have hij : i ≠ j := fun e ↦ Set.disjoint_left.mp h hi (e ▸ hj)
    exact ((siteMatrix_commute hij M N).map matrixOperator).symm
  apply StarAlgebra.adjoin_le
  intro X hX
  exact (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun Y hY ↦
    ⟨(comm hX hY).eq, (comm hX (siteGenerators_star hY)).eq⟩

private noncomputable def twoSiteLocal : twoSiteObservables.Local where
  arc _ I := StarAlgebra.adjoin ℂ (siteGenerators I)
  arc_mono _ _ _ h := StarAlgebra.adjoin_mono (siteGenerators_mono h)
  commute _ I J h x hx y hy := by
    have hx' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ (siteGenerators I) hx
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hx')
      y (siteAdjoin_le_centralizer h.symm hy)).1.symm
  eventually_carry_mem I J h := Eventually.of_forall fun k l hkl x hx ↦ by
    have hcarry : twoSiteObservables.carry hkl = StarAlgHom.id ℂ _ := by
      induction l, hkl using Nat.le_induction with
      | base => exact twoSiteObservables.carry_refl k _
      | succ l hkl ih => rw [twoSiteObservables.carry_succ hkl, ih]; rfl
    rw [hcarry]
    exact StarAlgebra.adjoin_mono (siteGenerators_mono (subset_closure.trans h)) hx

example (k : ℕ) :
    let I := ProperArc.ofIoo (-1) 1 (by norm_num)
    markedPoint true ∉ (I : Set (OnePoint ℝ)) ∧
      ∃ x ∈ twoSiteLocal.arc k I, ∀ c : ℂ, x ≠ c • (1 : TwoSiteSpace →L[ℂ] TwoSiteSpace) := by
  dsimp only
  refine ⟨?_, matrixOperator (siteMatrix false (Matrix.single 0 1 1)), ?_, ?_⟩
  · rw [ProperArc.coe_ofIoo, markedPoint, ite_eq_left rfl]
    rintro ⟨y, hy, heq⟩
    have : y = 2 := OnePoint.coe_injective heq
    subst y
    norm_num at hy
  · apply StarAlgebra.subset_adjoin
    refine ⟨false, Matrix.single 0 1 1, ?_, rfl⟩
    rw [ProperArc.coe_ofIoo]
    exact ⟨0, by norm_num, rfl⟩
  · intro c hc
    have hM : siteMatrix false (Matrix.single 0 1 1) = c • 1 :=
      matrixOperator.injective (by simpa using hc)
    have hentry := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
      M (0, 0) (1, 0)) hM
    norm_num [siteMatrix, Matrix.single, Matrix.kronecker_apply, Matrix.one_apply] at hentry

end TwoSites

end StageTower

end CftAnyons
