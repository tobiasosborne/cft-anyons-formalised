/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Results.Nets.AlphabetChart
public import CftAnyons.Results.Nets.StrongGateApproximation

/-! # Finite-alphabet approximation of supported gates -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology lp
open ContinuousLinearMap Filter

namespace CftAnyons

private theorem finiteDimensional_alphabetProjection {ι β E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis (ι → β) ℂ E) (G : Finset β) :
    FiniteDimensional ℂ (LinearMap.range (alphabetProjection b (G : Set β)).toLinearMap) := by
  let G' : Set β := G
  let X : Set E := b '' {w | ∀ i, w i ∈ G'}
  have hX : X = Set.range (fun w : ι → G' ↦ b (fun i ↦ w i)) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun i ↦ ⟨w i, hw i⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, fun i ↦ (w i).property, rfl⟩
  let : Finite G' := G.finite_toSet
  let := FiniteDimensional.span_of_finite ℂ (hX.symm ▸ Set.finite_range _)
  change FiniteDimensional ℂ (Submodule.span ℂ X).topologicalClosure.starProjection.range
  rw [Submodule.range_starProjection, Submodule.topologicalClosure_eq_self]
  infer_instance

private theorem tensor_one_faithful {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (z : K) (hz : ‖z‖ = 1)
    (a : D →L[ℂ] D) (h : HilbertTensor.map a (1 : K →L[ℂ] K) = 1) : a = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  let J := (HilbertTensor.tmul (E := D) (F := K)).flip z
  have hJ : Isometry J := AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    simp [J, hz]
  apply hJ.injective
  simpa only [J, flip_apply, HilbertTensor.map_tmul, one_apply_eq_self] using
    DFunLike.congr_fun h (HilbertTensor.tmul x z)

private theorem tensor_one_unitary {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (z : K) (hz : ‖z‖ = 1) (a : D →L[ℂ] D)
    (h : HilbertTensor.map a (1 : K →L[ℂ] K) ∈ unitary _) : a ∈ unitary _ := by
  have hm (r s : D →L[ℂ] D) :
      HilbertTensor.map (r * s) (1 : K →L[ℂ] K) =
        HilbertTensor.map r (1 : K →L[ℂ] K) * HilbertTensor.map s (1 : K →L[ℂ] K) := by
    change HilbertTensor.map (r ∘L s) (1 : K →L[ℂ] K) =
      HilbertTensor.map r (1 : K →L[ℂ] K) ∘L HilbertTensor.map s (1 : K →L[ℂ] K)
    rw [← HilbertTensor.map_comp, one_def, comp_id]
  rw [Unitary.mem_iff] at h ⊢
  constructor
  · apply tensor_one_faithful z hz
    simpa only [hm, HilbertTensor.star_map, star_one] using h.1
  · apply tensor_one_faithful z hz
    simpa only [hm, HilbertTensor.star_map, star_one] using h.2

/-- `module: local-gate-approximation.gates` -/
theorem exists_spin_gates_tendsto {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Countable β] {m width : ℕ} [NeZero m]
    (b : HilbertBasis (ZMod m → β) ℂ E) (g : BinGate b width)
    (G : ℕ → Finset β) (hG : Monotone G) (hGβ : ∀ x, ∃ j, x ∈ G j)
    (d : ℕ → ℕ) (σ : ∀ j, Fin (d j) ↪ β) (hσ : ∀ j, Set.range (σ j) = G j)
    (e : ∀ j, SpinWords m (d j) →L[ℂ] E)
    (he : ∀ j v, e j (spinWordBasis m (d j) v) = b (σ j ∘ v))
    (he1 : ∀ j, (e j)† ∘L e j = 1) :
    ∃ L : ∀ j, BinGate (spinWordBasis m (d j)) width,
      (∀ j, (L j).start = g.start ∧ (L j).size = g.size) ∧ ∀ ψ,
        Tendsto (fun j ↦ (e j ∘L (L j).op ∘L (e j)† + (1 - e j ∘L (e j)†)) ψ)
          atTop (𝓝 (g.op ψ)) := by
  classical
  by_cases hb : Nonempty β
  swap
  · have : IsEmpty β := not_nonempty_iff.mp hb
    have hz (x : E) : x = 0 := by
      simpa only [tsum_empty] using (b.hasSum_repr x).tsum_eq.symm
    refine ⟨fun j ↦ ⟨g.start, g.size, g.size_le, 1, one_mem _, IsBinSupportedOn.one⟩,
      fun _ ↦ ⟨rfl, rfl⟩, fun ψ ↦ ?_⟩
    simpa only [hz] using (tendsto_const_nhds (x := (0 : E)) (f := atTop))
  let A : Set (ZMod m) := cyclicArc m g.size g.start
  let q := Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ ↦ β)
  let D := ℓ²(A → β, ℂ)
  let K := ℓ²((Aᶜ : Set (ZMod m)) → β, ℂ)
  let bD : HilbertBasis (A → β) ℂ D := .ofRepr (LinearIsometryEquiv.refl ℂ D)
  let bK : HilbertBasis ((Aᶜ : Set (ZMod m)) → β) ℂ K :=
    .ofRepr (LinearIsometryEquiv.refl ℂ K)
  obtain ⟨T, hT⟩ := b.exists_isometryEquiv_of_equiv (bD.tensor bK) q
  have hT' (w : ZMod m → β) :
      T (b w) = HilbertTensor.tmul (bD (q w).1) (bK (q w).2) := by
    rw [hT, HilbertBasis.tensor_apply]
  have hq (u v : ZMod m → β) : (q u).2 = (q v).2 ↔ ∀ i ∉ A, u i = v i :=
    ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i i.property⟩
  obtain ⟨f, hf⟩ := g.isBinSupportedOn
  let out : (Aᶜ : Set (ZMod m)) → β := fun _ ↦ Classical.choice hb
  let z := bK out
  let J := (HilbertTensor.tmul (E := D) (F := K)).flip z
  let o := J† ∘L T.conjStarAlgEquiv g.op ∘L J
  have hJ (u : A → β) : J (bD u) = T (b (q.symm (u, out))) := by
    rw [hT', q.apply_symm_apply]
    rfl
  have ho (u v : A → β) : ⟪bD u, o (bD v)⟫_ℂ = f u v := by
    simp only [o, comp_apply, adjoint_inner_right, hJ,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.inner_map_map, hf]
    have hinside (r : A → β) : (fun i : A ↦ q.symm (r, out) i) = r :=
      congrArg Prod.fst (q.apply_symm_apply (r, out))
    rw [hinside, hinside, ← hq]
    simp
  let lift (a : D →L[ℂ] D) : E →L[ℂ] E :=
    T.conjStarAlgEquiv.symm (HilbertTensor.map a (1 : K →L[ℂ] K))
  have hlift (a : D →L[ℂ] D) (u v : ZMod m → β) :
      ⟪b u, lift a (b v)⟫_ℂ =
        if ∀ i ∉ A, u i = v i then ⟪bD (q u).1, a (bD (q v).1)⟫_ℂ else 0 := by
    rw [← T.inner_map_map, show T (lift a (b v)) =
      HilbertTensor.map a 1 (T (b v)) by simp [lift]]
    simp only [hT', HilbertTensor.map_tmul, one_apply_eq_self, HilbertTensor.inner_tmul,
      orthonormal_iff_ite.mp bK.orthonormal]
    simp only [hq, mul_ite, mul_one, mul_zero]
  have hop : lift o = g.op := wordBasis_matrix_ext (b := b) b fun u v ↦ by
    rw [hlift, hf, ho]
    split_ifs <;> rfl
  have hou : o ∈ unitary (D →L[ℂ] D) := by
    apply tensor_one_unitary z (bK.orthonormal.1 out)
    have h := Unitary.map_mem T.conjStarAlgEquiv g.op_mem_unitary
    simpa only [← hop, lift, StarAlgEquiv.apply_symm_apply] using h
  let Q (j : ℕ) := alphabetProjection bD (G j : Set β)
  have hmono : Monotone (fun j ↦ (G j : Set β)) := fun i j h ↦ hG h
  have hcover : ⋃ j, (G j : Set β) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hGβ x)
  have hQ (j) : IsStarProjection (Q j) := isStarProjection_alphabetProjection _ _
  have hQmono (j) : Q (j + 1) ∘L Q j = Q j := by
    have h : Q j ∘L Q (j + 1) = Q j :=
      alphabetProjection_comp_of_subset bD (hmono (Nat.le_succ j))
    simpa only [adjoint_comp, (hQ j).isSelfAdjoint.adjoint_eq,
      (hQ (j + 1)).isSelfAdjoint.adjoint_eq] using congrArg adjoint h
  obtain ⟨a, hau, haQ, -, ha⟩ := exists_unitary_tendsto_of_finiteRank o hou Q hQ
    (fun j ↦ finiteDimensional_alphabetProjection bD (G j)) hQmono
    (tendsto_alphabetProjection bD hmono hcover)
  have hunit (j) : lift (a j) ∈ unitary (E →L[ℂ] E) :=
    Unitary.map_mem T.conjStarAlgEquiv.symm (HilbertTensor.map_mem_unitary (hau j) (one_mem _))
  let P (j : ℕ) := alphabetProjection b (G j : Set β)
  let R (j : ℕ) := alphabetProjection bK (G j : Set β)
  have hP (j) : T.conjStarAlgEquiv (P j) = HilbertTensor.map (Q j) (R j) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := T.surjective x
    have heq : (T : E →L[ℂ] _) ∘L P j = HilbertTensor.map (Q j) (R j) ∘L T := by
      apply wordBasis_ext (b := b)
      intro w
      simp only [P, Q, R, comp_apply, alphabetProjection_apply_basis]
      have h : (∀ i, w i ∈ (G j : Set β)) ↔ (∀ i : A, (q w).1 i ∈ (G j : Set β)) ∧
          ∀ i : (Aᶜ : Set (ZMod m)), (q w).2 i ∈ (G j : Set β) := by
        refine ⟨fun h ↦ ⟨fun i ↦ h i, fun i ↦ h i⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
        by_cases hi : i ∈ A
        · exact h₁ ⟨i, hi⟩
        · exact h₂ ⟨i, hi⟩
      change T _ = HilbertTensor.map (Q j) (R j) (T (b w))
      rw [hT', HilbertTensor.map_tmul]
      simp only [Q, R, alphabetProjection_apply_basis]
      by_cases h₁ : ∀ i : A, (q w).1 i ∈ (G j : Set β)
      · by_cases h₂ : ∀ i : (Aᶜ : Set (ZMod m)), (q w).2 i ∈ (G j : Set β)
        · rw [ite_eq_left (h.mpr ⟨h₁, h₂⟩), ite_eq_left h₁, ite_eq_left h₂, hT']
        · rw [ite_eq_right fun h' ↦ h₂ (h.mp h').2, ite_eq_right h₂, map_zero, map_zero]
      · rw [ite_eq_right fun h' ↦ h₁ (h.mp h').1, ite_eq_right h₁, map_zero, map_zero, zero_apply]
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using DFunLike.congr_fun heq y
  have hc (j) : lift (a j) ∘L P j = P j ∘L lift (a j) := by
    apply T.conjStarAlgEquiv.injective
    change T.conjStarAlgEquiv (lift (a j) * P j) = T.conjStarAlgEquiv (P j * lift (a j))
    simp only [map_mul, hP, lift, StarAlgEquiv.apply_symm_apply]
    change HilbertTensor.map (a j) (1 : K →L[ℂ] K) ∘L HilbertTensor.map (Q j) (R j) =
      HilbertTensor.map (Q j) (R j) ∘L HilbertTensor.map (a j) (1 : K →L[ℂ] K)
    rw [← HilbertTensor.map_comp, ← HilbertTensor.map_comp, one_def, id_comp, comp_id, haQ]
  have hp (j) : e j ∘L (e j)† = P j := by
    obtain ⟨e₀, -, hp₀, h₀⟩ := alphabet_chart b (σ j)
    have eq : e j = e₀ := wordBasis_ext (b := spinWordBasis m (d j))
      fun v ↦ (he j v).trans (h₀ v).symm
    rw [eq, hp₀, hσ]
  let L (j : ℕ) := (e j)† ∘L lift (a j) ∘L e j
  have hint (j) : e j ∘L L j = lift (a j) ∘L e j := by
    change e j ∘L ((e j)† ∘L lift (a j) ∘L e j) = _
    rw [← comp_assoc (e j), hp, ← comp_assoc (P j), ← hc, comp_assoc, ← hp j,
      comp_assoc, he1, one_def, comp_id]
  have hLunit (j) : L j ∈ unitary _ := by
    have hn (x : SpinWords m (d j)) : ‖L j x‖ = ‖x‖ := by
      rw [← (e j).norm_map_iff_adjoint_comp_self.mpr (he1 j) (L j x)]
      change ‖(e j ∘L L j) x‖ = _
      rw [hint, comp_apply, (lift (a j)).norm_map_of_mem_unitary (hunit j),
        (e j).norm_map_iff_adjoint_comp_self.mpr (he1 j)]
    let V : SpinWords m (d j) →ₗᵢ[ℂ] SpinWords m (d j) :=
      { (L j).toLinearMap with norm_map' := hn }
    exact ((Unitary.linearIsometryEquiv (𝕜 := ℂ)).symm (V.toLinearIsometryEquiv rfl)).property
  have hs (j) : IsBinSupportedOn b A (lift (a j)) :=
    ⟨fun u v ↦ ⟪bD u, a j (bD v)⟫_ℂ, fun u v ↦ by
      rw [hlift]
      split_ifs <;> rfl⟩
  refine ⟨fun j ↦ ⟨g.start, g.size, g.size_le, L j, hLunit j,
    isBinSupportedOn_chart_compression b (σ j) (e j) (he j) A _ (hs j)⟩,
    fun _ ↦ ⟨rfl, rfl⟩, fun ψ ↦ ?_⟩
  have hlim : ∀ x, Tendsto (fun j ↦ lift (a j) x) atTop (𝓝 (g.op x)) := by
    apply b.tendsto_apply_of_tendsto_basis (C := 1)
    · exact fun j ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [(lift (a j)).norm_map_of_mem_unitary (hunit j), one_mul]
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [g.op.norm_map_of_mem_unitary g.op_mem_unitary, one_mul]
    · intro w
      rw [← hop]
      simpa only [lift, T.symm_conjStarAlgEquiv_apply_apply, hT',
        HilbertTensor.map_tmul, one_apply_eq_self, flip_apply, Function.comp_def] using
        T.symm.continuous.tendsto _ |>.comp
          (((HilbertTensor.tmul (E := D) (F := K)).flip (bK (q w).2)).continuous.tendsto _ |>.comp
            (ha (bD (q w).1)))
  have hPψ := tendsto_alphabetProjection b hmono hcover ψ
  have hd : Tendsto (fun j ↦ lift (a j) (P j ψ - ψ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [(lift (a _)).norm_map_of_mem_unitary (hunit _)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hPψ)
  have hlim₁ : Tendsto (fun j ↦ lift (a j) (P j ψ)) atTop (𝓝 (g.op ψ)) := by
    simpa only [map_sub, sub_add_cancel, zero_add] using hd.add (hlim ψ)
  have hlim₂ := tendsto_const_nhds (x := ψ) (f := atTop) |>.sub
    (tendsto_alphabetProjection b hmono hcover ψ)
  have hident (j : ℕ) : e j ∘L L j ∘L (e j)† = lift (a j) ∘L P j := by
    rw [← comp_assoc, hint, comp_assoc, hp]
  simpa only [hident, hp, add_apply, sub_apply, one_apply_eq_self, sub_self, add_zero, comp_apply]
    using hlim₁.add hlim₂

end CftAnyons
