/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison
public import CftAnyons.ForMathlib.StarHomLift
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # The compatible representation of a tower of stage algebras -/

@[expose] public section

open Filter Set ContinuousLinearMap InnerProductSpace
open scoped CStarAlgebra InnerProduct InnerProductSpace Topology

namespace CftAnyons.StageTower.Observables

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {T : StageTower K 𝓗}

private def carry (O : T.Observables) {k l : ℕ} (h : k ≤ l) : O.𝔄 k →⋆ₐ[ℂ] O.𝔄 l :=
  Nat.leRecOn h (next := fun {i} f ↦ (O.α i).comp f) (StarAlgHom.id ℂ (O.𝔄 k))

private theorem carry_succ (O : T.Observables) {k l : ℕ} (h : k ≤ l) (a : O.𝔄 k) :
    carry O (Nat.le_succ_of_le h) a = O.α l (carry O h a) := by
  simp [carry, Nat.leRecOn_succ h]

private theorem carry_succ_left (O : T.Observables) {k l : ℕ} (h : k + 1 ≤ l) (a : O.𝔄 k) :
    carry O h (O.α k a) = carry O (le_trans (Nat.le_succ k) h) a := by
  induction l, h using Nat.le_induction with
  | base => simp [carry, Nat.leRecOn_self, Nat.leRecOn_succ']
  | succ l h ih => rw [carry_succ O h, carry_succ O ((Nat.le_succ k).trans h), ih]

omit [CompleteSpace G] in
private theorem range_mono (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ) :
    Monotone (fun k ↦ Set.range (j k)) :=
  monotone_nat_of_le_succ fun k ↦ by
    rintro _ ⟨ψ, rfl⟩
    exact ⟨T.V k ψ, hj k ψ⟩

omit [CompleteSpace G] in
private theorem mem_later_range (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (k : ℕ) {x : G} (hx : x ∈ ⋃ i, Set.range (j i)) :
    ∃ l, k ≤ l ∧ ∃ ψ, j l ψ = x := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨max k i, le_max_left .., range_mono j hj (le_max_right k i) hi⟩

omit [CompleteSpace G] in
private theorem ext_later (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (k : ℕ) {A B : G →L[ℂ] G}
    (h : ∀ l, k ≤ l → ∀ ψ, A (j l ψ) = B (j l ψ)) : A = B := by
  ext1 x
  exact congrFun (Continuous.ext_on hdense A.continuous B.continuous fun y hy ↦ by
    obtain ⟨l, hl, ψ, rfl⟩ := mem_later_range j hj k hy
    exact h l hl ψ) x

private theorem exists_stage_action (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (k : ℕ) (a : O.𝔄 k) :
    ∃ A : G →L[ℂ] G, ∀ l (h : k ≤ l) ψ, A (j l ψ) = j l (O.π l (carry O h a) ψ) := by
  -- The nested graphs form the graph of the bounded action on the dense union.
  let f (l : {l : ℕ // k ≤ l}) : K l →ₗ[ℂ] G × G :=
    (j l).toLinearMap.prod ((j l).toLinearMap.comp (O.π l (carry O l.property a)).toLinearMap)
  have heval (l : {l : ℕ // k ≤ l}) (ψ : K l) :
      f l ψ = (j l ψ, j l (O.π l (carry O l.property a) ψ)) := rfl
  have hmono : Monotone (fun l ↦ LinearMap.range (f l)) := by
    intro ⟨i, hi⟩ ⟨l, hl⟩ hil
    change i ≤ l at hil
    induction l, hil using Nat.le_induction with
    | base => exact le_rfl
    | succ l hil ih =>
      apply (ih (le_trans hi hil)).trans
      rintro _ ⟨ψ, rfl⟩
      refine ⟨T.V l ψ, ?_⟩
      have hinter := DFunLike.congr_fun (O.π_α_comp_V l (carry O (le_trans hi hil) a)) ψ
      change O.π (l + 1) (O.α l (carry O (le_trans hi hil) a)) (T.V l ψ) =
        T.V l (O.π l (carry O (le_trans hi hil) a) ψ) at hinter
      simp only [heval, carry_succ O (le_trans hi hil), hinter, hj]
  let D := ⨆ l, LinearMap.range (f l)
  have hD (p : D) : ∃ l ψ, f l ψ = p.val :=
    (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp p.property
  let e : D →L[ℂ] G := (ContinuousLinearMap.fst ℂ G G).comp D.subtypeL
  let g : D →L[ℂ] G := (ContinuousLinearMap.snd ℂ G G).comp D.subtypeL
  have he : DenseRange e := hdense.mono fun x hx ↦ by
    obtain ⟨l, hl, ψ, rfl⟩ := mem_later_range j hj k hx
    exact ⟨⟨f ⟨l, hl⟩ ψ, Submodule.mem_iSup_of_mem ⟨l, hl⟩ ⟨ψ, rfl⟩⟩, rfl⟩
  have hn : ∀ p : D, ‖g p‖ ≤ ‖a‖ * ‖e p‖ := by
    intro p
    obtain ⟨⟨l, hl⟩, ψ, hp⟩ := hD p
    change ‖p.val.2‖ ≤ ‖a‖ * ‖p.val.1‖
    rw [← hp, heval, (j l).norm_map, (j l).norm_map]
    refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (NonUnitalStarAlgHom.norm_apply_le (O.π l) _).trans
      (NonUnitalStarAlgHom.norm_apply_le (carry O hl) a)
  refine ⟨g.toLinearMap.extendOfNorm e.toLinearMap, fun l h ψ ↦ ?_⟩
  let p : D := ⟨f ⟨l, h⟩ ψ, Submodule.mem_iSup_of_mem ⟨l, h⟩ ⟨ψ, rfl⟩⟩
  exact LinearMap.extendOfNorm_eq (f := g.toLinearMap) (e := e.toLinearMap) he ⟨‖a‖, hn⟩ p

/-- The compatible stage actions extend to unital star representations on the limit.
`module: observable-limit-irreducible.exists` -/
theorem exists_limitRep
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) :
    ∃ σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G),
      (∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ)) ∧
        ∀ k a, σ (k + 1) (O.α k a) = σ k a := by
  choose A hA using exists_stage_action O j hj hdense
  have hadj (k : ℕ) (a : O.𝔄 k) (x y : G) :
      ⟪A k (star a) x, y⟫_ℂ = ⟪x, A k a y⟫_ℂ := by
    have H (l : ℕ) (hl : k ≤ l) (u v : K l) :
        ⟪A k (star a) (j l u), j l v⟫_ℂ = ⟪j l u, A k a (j l v)⟫_ℂ := by
      rw [hA k (star a) l hl, hA k a l hl, (j l).inner_map_map, (j l).inner_map_map,
        map_star, map_star]
      exact adjoint_inner_left _ _ _
    have H' (x y : G) (hx : x ∈ ⋃ i, Set.range (j i)) (hy : y ∈ ⋃ i, Set.range (j i)) :
        ⟪A k (star a) x, y⟫_ℂ = ⟪x, A k a y⟫_ℂ := by
      obtain ⟨i, hi, u, rfl⟩ := mem_later_range j hj k hx
      obtain ⟨l, hl, v, rfl⟩ := mem_later_range j hj i hy
      obtain ⟨u', hu'⟩ := range_mono j hj hl (Set.mem_range_self u)
      rw [← hu']
      exact H l (hi.trans hl) u' v
    refine hdense.induction (P := fun x ↦ ⟪A k (star a) x, y⟫_ℂ = ⟪x, A k a y⟫_ℂ)
      (fun x hx ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    exact hdense.induction (P := fun y ↦ ⟪A k (star a) x, y⟫_ℂ = ⟪x, A k a y⟫_ℂ)
      (fun y hy ↦ H' x y hx hy) (isClosed_eq (by fun_prop) (by fun_prop)) y
  let σ (k : ℕ) : O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G) :=
    { toFun := A k
      map_one' := ext_later j hj hdense k fun l h ψ ↦ by simp [hA k 1 l h ψ]
      map_zero' := ext_later j hj hdense k fun l h ψ ↦ by simp [hA k 0 l h ψ]
      map_add' := fun a b ↦ ext_later j hj hdense k fun l h ψ ↦ by
        simp only [add_apply, hA _ _ l h, map_add]
      map_mul' := fun a b ↦ ext_later j hj hdense k fun l h ψ ↦ by
        simp only [mul_apply_eq_comp, hA _ _ l h, map_mul]
      commutes' := fun c ↦ ext_later j hj hdense k fun l h ψ ↦ by
        simp [hA k _ l h ψ, Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by
        ext1 x
        apply ext_inner_right ℂ
        intro y
        exact (hadj k a x y).trans (adjoint_inner_left _ _ _).symm }
  refine ⟨σ, fun k a ψ ↦ ?_, fun k a ↦ ?_⟩
  · simpa [σ, carry, Nat.leRecOn_self] using hA k a k (le_refl k) ψ
  · apply ext_later j hj hdense (k + 1)
    intro l h ψ
    change A (k + 1) (O.α k a) (j l ψ) = A k a (j l ψ)
    rw [hA _ _ l h, hA _ _ l ((Nat.le_succ k).trans h), carry_succ_left]

private theorem rep_carry (O : T.Observables) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) {k l : ℕ} (h : k ≤ l) (a : O.𝔄 k) :
    σ l (carry O h a) = σ k a := by
  induction l, h using Nat.le_induction with
  | base => simp [carry, Nat.leRecOn_self]
  | succ l h ih => rw [carry_succ O h, hσα, ih]

/-- On a dense union of stage ranges, the compatible limit representation is unique.
`module: observable-limit-irreducible.unique` -/
theorem limitRep_unique
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k)))
    (σ σ' : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a)
    (hσ' : ∀ k a (ψ : K k), σ' k a (j k ψ) = j k (O.π k a ψ))
    (hσα' : ∀ k a, σ' (k + 1) (O.α k a) = σ' k a) : σ = σ' := by
  funext k
  ext1 a
  apply ext_later j hj hdense k
  intro l hl ψ
  rw [← rep_carry O σ hσα hl a, ← rep_carry O σ' hσα' hl a, hσ, hσ']

-- Reduction uses compatibility of the representations. The interface also supplies nesting.
set_option linter.unusedVariables false in
/-- Each later stage projection commutes with the action of an earlier stage.
`module: observable-limit-irreducible.reduce` -/
theorem limitRep_commute_proj
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) {k l : ℕ} (hkl : k ≤ l) (a : O.𝔄 k) :
    Commute (σ k a) ((j l).toContinuousLinearMap ∘L (j l).toContinuousLinearMap†) := by
  rw [← rep_carry O σ hσα hkl a]
  generalize carry O hkl a = b
  let J := (j l).toContinuousLinearMap
  have h₁ (c : O.𝔄 l) : (σ l c) ∘L J = J ∘L (O.π l c) := by ext1 ψ; exact hσ l c ψ
  have h₂ := congrArg adjoint (h₁ (star b))
  simp only [adjoint_comp, map_star, ← star_eq_adjoint, star_star] at h₂
  change (σ l b ∘L (J ∘L J†)) = ((J ∘L J†) ∘L σ l b)
  rw [← comp_assoc, h₁, comp_assoc, comp_assoc, h₂]

private theorem tendsto_stage_projection (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (x : G) :
    Tendsto (fun k ↦ j k (((j k).toContinuousLinearMap†) x)) atTop (𝓝 x) := by
  let U (k : ℕ) := (j k).range
  have hm : Monotone U := range_mono j hj
  let : ∀ k, (U k).HasOrthogonalProjection := fun k ↦ by
    have : CompleteSpace (U k) :=
      (j k).isometry.isUniformInducing.isComplete_range.completeSpace_coe
    infer_instance
  have hd : ⊤ ≤ (⨆ k, U k).topologicalClosure := by
    intro y _
    change y ∈ ((⨆ k, U k).topologicalClosure : Set G)
    rw [Submodule.topologicalClosure_coe]
    exact closure_mono (Set.iUnion_subset fun k ↦ le_iSup U k) (hdense y)
  have he (k : ℕ) : j k (((j k).toContinuousLinearMap†) x) = (U k).starProjection x := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    change ⟪x - j k (((j k).toContinuousLinearMap†) x), j k u⟫_ℂ = 0
    rw [inner_sub_left, (j k).inner_map_map, sub_eq_zero]
    exact (adjoint_inner_left (j k).toContinuousLinearMap u x).symm
  simpa only [he] using Submodule.starProjection_tendsto_self U hm x hd

private theorem exists_strong_approximation (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hsurj : ∀ k, Function.Surjective (O.π k))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (B : G →L[ℂ] G) :
    ∃ a : ∀ k, O.𝔄 k, ∀ x, Tendsto (fun k ↦ σ k (a k) x) atTop (𝓝 (B x)) := by
  -- Use bounded lifts of the compressions to approximate the operator on each vector.
  let J (k : ℕ) := (j k).toContinuousLinearMap
  let Q (k : ℕ) := J k ∘L (J k)†
  let C (k : ℕ) := (J k)† ∘L (B ∘L J k)
  have hJ (k : ℕ) : ‖J k‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by simp [J]
  have hJ' (k : ℕ) : ‖(J k)†‖ ≤ 1 :=
    ((adjoint (𝕜 := ℂ)).norm_map (J k)).le.trans (hJ k)
  have hC (k : ℕ) : ‖C k‖ ≤ ‖B‖ := calc
    ‖C k‖ ≤ ‖(J k)†‖ * (‖B‖ * ‖J k‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖B‖ * 1) := by gcongr; exacts [hJ' k, hJ k]
    _ = ‖B‖ := by simp
  choose b hb using fun k ↦ hsurj k (C k)
  choose a ha hnorm using fun k ↦ StarAlgHom.exists_apply_eq_norm_le (O.π k) (b k)
  have hσnorm (k : ℕ) : ‖σ k (a k)‖ ≤ ‖B‖ :=
    (NonUnitalStarAlgHom.norm_apply_le _ _).trans ((hnorm k).trans (hb k ▸ hC k))
  have hQ (k : ℕ) : ‖Q k‖ ≤ 1 := (opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul (hJ k) (hJ' k) (norm_nonneg _) zero_le_one)
  have hlim (x : G) : Tendsto (fun k ↦ Q k x) atTop (𝓝 x) :=
    tendsto_stage_projection j hj hdense x
  refine ⟨a, fun x ↦ ?_⟩
  have he (k : ℕ) : σ k (a k) (Q k x) = Q k (B (Q k x)) := by
    change σ k (a k) (j k (((J k)†) x)) = _
    rw [hσ, ha, hb]
    rfl
  have hdiff (k : ℕ) : ‖σ k (a k) x - Q k (B x)‖ ≤
      ‖B‖ * ‖Q k x - x‖ + ‖B‖ * ‖Q k x - x‖ := by
    have hsplit : σ k (a k) x - Q k (B x) =
        σ k (a k) (x - Q k x) + Q k (B (Q k x - x)) := by
      rw [map_sub, map_sub, map_sub, he]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
      exact le_of_opNorm_le _ (hσnorm k) _
    · exact (le_of_opNorm_le _ (hQ k) _).trans (by simpa only [one_mul] using B.le_opNorm _)
  have hzero : Tendsto (fun k ↦ σ k (a k) x - Q k (B x)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := ‖B‖) |>.mul
      (tendsto_iff_norm_sub_tendsto_zero.mp (hlim x))
    exact squeeze_zero_norm hdiff (by simpa using h.add h)
  simpa using hzero.add (hlim (B x))

omit [CompleteSpace G] in
private theorem exists_rankOne_apply {ζ : G} (hζ : ζ ≠ 0) (y : G) :
    ∃ B : G →L[ℂ] G, B ζ = y ∧
      ∀ x, B x = (⟪ζ, x⟫_ℂ * (⟪ζ, ζ⟫_ℂ)⁻¹) • y := by
  refine ⟨rankOne ℂ ((⟪ζ, ζ⟫_ℂ)⁻¹ • y) ζ, ?_, fun x ↦ ?_⟩
  · rw [rankOne_apply, smul_smul, mul_inv_cancel₀ (inner_self_ne_zero.mpr hζ), one_smul]
  · rw [rankOne_apply, smul_smul]

-- The interface supplies compatibility. Strong approximation uses only the individual actions.
set_option linter.unusedVariables false in
/-- Every bounded operator in the commutant of the stage actions is scalar.
`module: observable-limit-irreducible.irreducible` -/
theorem limitRep_centralizer
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hsurj : ∀ k, Function.Surjective (O.π k))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) :
    Set.centralizer (⋃ k, Set.range (σ k)) ⊆ Set.range fun z : ℂ ↦ z • (1 : G →L[ℂ] G) := by
  intro R hR
  cases subsingleton_or_nontrivial G with
  | inl hG => exact ⟨0, Subsingleton.elim _ _⟩
  | inr hG =>
    obtain ⟨ζ, hζ⟩ := exists_ne (0 : G)
    refine ⟨⟪ζ, R ζ⟫_ℂ * (⟪ζ, ζ⟫_ℂ)⁻¹, ?_⟩
    ext1 y
    obtain ⟨B, hBy, hB⟩ := exists_rankOne_apply hζ y
    obtain ⟨a, ha⟩ := exists_strong_approximation O j hj hdense hsurj σ hσ B
    have he (k : ℕ) : σ k (a k) (R ζ) = R (σ k (a k) ζ) :=
      DFunLike.congr_fun (hR _ (Set.mem_iUnion.mpr ⟨k, Set.mem_range_self _⟩)) ζ
    have hlim := tendsto_nhds_unique (ha (R ζ)) <|
      ((R.continuous.tendsto (B ζ)).comp (ha ζ)).congr (fun k ↦ (he k).symm)
    simpa [hBy, hB (R ζ)] using hlim

-- The interface supplies compatibility. Strong approximation uses only the individual actions.
set_option linter.unusedVariables false in
/-- Each nonzero vector has dense orbit under the union of the stage actions.
`module: observable-limit-irreducible.cyclic` -/
theorem dense_limitRep_orbit
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hsurj : ∀ k, Function.Surjective (O.π k))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) (ζ : G) (hζ : ζ ≠ 0) :
    Dense (⋃ k, Set.range fun a : O.𝔄 k ↦ σ k a ζ) := by
  intro y
  obtain ⟨B, rfl, -⟩ := exists_rankOne_apply hζ y
  obtain ⟨a, ha⟩ := exists_strong_approximation O j hj hdense hsurj σ hσ B
  exact mem_closure_of_tendsto (ha ζ) (.of_forall fun k ↦
    Set.mem_iUnion.mpr ⟨k, ⟨a k, rfl⟩⟩)

end CftAnyons.StageTower.Observables
