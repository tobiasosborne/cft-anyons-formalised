/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# The split property of a net on the circle is spatial

A type I factor between the algebras of two arcs with disjoint closures splits the space as
`K₁ ⊗̂ K₂`, so that the first algebra acts on `K₁` and the second on `K₂`. The isometries in the
algebras of two auxiliary arcs absorb the multiplicity spaces, `K₁ ⊗̂ K₂ ≃ K₁` and `K₁ ⊗̂ K₂ ≃ K₂`.
Hence the two representations are unitarily equivalent to the identity representations. The proof
uses no modular theory.
-/

@[expose] public section

open ContinuousLinearMap Set
open TopologicalSpace (SeparableSpace)

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

/-! ### Unitaries on tensor products -/

section tensor

variable {H E E' G G' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']

/-- A unitary that intertwines `T` and `S` conjugates `T` to `S`. -/
private theorem conj_eq_of_intertwines {W : H ≃ₗᵢ[ℂ] E} {T : H →L[ℂ] H} {S : E →L[ℂ] E}
    (h : ∀ ξ, W (T ξ) = S (W ξ)) : W.conjStarAlgEquiv T = S := by
  ext ζ
  obtain ⟨ξ, rfl⟩ := W.surjective ζ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply, h]

/-- If `W` conjugates `T` to `S`, then it intertwines them. -/
private theorem intertwines_of_conj_eq {W : H ≃ₗᵢ[ℂ] E} {T : H →L[ℂ] H} {S : E →L[ℂ] E}
    (h : W.conjStarAlgEquiv T = S) (ξ : H) : W (T ξ) = S (W ξ) := by
  rw [← h, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply]

omit [CompleteSpace E] [CompleteSpace E'] [CompleteSpace G] [CompleteSpace G'] in
/-- The tensor product of two unitaries intertwines tensor products of intertwined operators. -/
private theorem exists_equiv_tensor (R : E ≃ₗᵢ[ℂ] E') (S : G ≃ₗᵢ[ℂ] G') :
    ∃ V : E ⊗̂ G ≃ₗᵢ[ℂ] E' ⊗̂ G', ∀ (a : E →L[ℂ] E) (a' : E' →L[ℂ] E') (b : G →L[ℂ] G)
      (b' : G' →L[ℂ] G'), (∀ x, R (a x) = a' (R x)) → (∀ y, S (b y) = b' (S y)) →
        ∀ ζ, V (HilbertTensor.map a b ζ) = HilbertTensor.map a' b' (V ζ) := by
  let V : E ⊗̂ G ≃ₗᵢ[ℂ] E' ⊗̂ G' := TensorProduct.completionMapIsometry R.toLinearIsometry
    S.toLinearIsometry R.surjective.denseRange S.surjective.denseRange
  have hV (x : E) (y : G) : V (tmul x y) = tmul (R x) (S y) :=
    TensorProduct.completionMapIsometry_apply_tmul R.toLinearIsometry S.toLinearIsometry
      R.surjective.denseRange S.surjective.denseRange x y
  refine ⟨V, fun a a' b b' ha hb ζ ↦ ?_⟩
  refine DFunLike.congr_fun (f := (V : E ⊗̂ G →L[ℂ] E' ⊗̂ G') ∘L HilbertTensor.map a b)
    (g := HilbertTensor.map a' b' ∘L (V : E ⊗̂ G →L[ℂ] E' ⊗̂ G'))
    (HilbertTensor.ext_tmul fun x y ↦ ?_) ζ
  change V (HilbertTensor.map a b (tmul x y)) = HilbertTensor.map a' b' (V (tmul x y))
  rw [HilbertTensor.map_tmul, hV, hV, HilbertTensor.map_tmul, ha, hb]

omit [CompleteSpace G] in
/-- Isometries of `E` with orthogonal ranges that span `E`, one for each vector of a Hilbert basis
of `G`, absorb the factor `G` of `E ⊗̂ G`. The absorbing unitary intertwines `a ⊗ 1` and `a` if `a`
commutes with the isometries. -/
private theorem exists_absorbing_equiv {ι : Type*} [DecidableEq ι] (g : HilbertBasis ι ℂ G)
    {σ : ι → E →L[ℂ] E} (hσ : ∀ i j, star (σ i) * σ j = if i = j then 1 else 0)
    (hsum : ∀ x, HasSum (fun i ↦ σ i (star (σ i) x)) x) :
    ∃ V : E ⊗̂ G ≃ₗᵢ[ℂ] E, ∀ a : E →L[ℂ] E, (∀ i, Commute a (σ i)) →
      ∀ ζ, V (HilbertTensor.map a 1 ζ) = a (V ζ) := by
  let v (p : E × ι) : E ⊗̂ G := tmul p.1 (g p.2)
  have hv : Dense (Submodule.span ℂ (range v) : Set (E ⊗̂ G)) := by
    have hle : Submodule.span ℂ {z : E ⊗̂ G | ∃ x y, tmul x y = z} ≤
        (Submodule.span ℂ (range v)).topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      refine (tmul x).mapsTo_of_dense_span
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr g.dense_span)
        (Submodule.isClosed_topologicalClosure _) ?_ y
      rintro _ ⟨i, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, i), rfl⟩)
    exact fun ζ ↦ closure_minimal hle (Submodule.isClosed_topologicalClosure _)
      (HilbertTensor.dense_span_tmul ζ)
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq v (fun p ↦ σ p.2 p.1) hv fun p q ↦ by
    have h : inner ℂ (σ p.2 p.1) (σ q.2 q.1) = inner ℂ p.1 ((star (σ p.2) * σ q.2) q.1) := by
      rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
    rw [h, hσ, HilbertTensor.inner_tmul, orthonormal_iff_ite.mp g.orthonormal]
    split_ifs <;> simp
  have hsurj : Function.Surjective V := fun x ↦ by
    have hc : IsClosed (LinearMap.range V.toLinearMap : Set E) :=
      V.isometry.isClosedEmbedding.isClosed_range
    exact hc.mem_of_tendsto (hsum x) (.of_forall fun t ↦
      Submodule.sum_mem _ fun i _ ↦ ⟨v (star (σ i) x, i), hV _⟩)
  refine ⟨.ofSurjective V hsurj, fun a ha ζ ↦ ?_⟩
  refine DFunLike.congr_fun (f := V.toContinuousLinearMap ∘L HilbertTensor.map a 1)
    (g := a ∘L V.toContinuousLinearMap) (ContinuousLinearMap.ext_on hv ?_) ζ
  rintro _ ⟨⟨x, i⟩, rfl⟩
  have h := hV (a x, i)
  change V (HilbertTensor.map a 1 (tmul x (g i))) = a (V (v (x, i)))
  rw [HilbertTensor.map_tmul, one_apply_eq_self, hV]
  exact h.trans (DFunLike.congr_fun (ha i).eq x).symm

omit [CompleteSpace G] in
/-- Slicing with a unit vector of the second factor recovers `a` from `a ⊗ 1`. -/
private theorem slice_map_one {w : G} (hw : ‖w‖ = 1) (a : E →L[ℂ] E) (x : E) :
    adjoint (tmul.flip w) (HilbertTensor.map a (1 : G →L[ℂ] G) (tmul x w)) = a x :=
  ext_inner_left ℂ fun y ↦ by
    rw [adjoint_inner_right, HilbertTensor.map_tmul, flip_apply, HilbertTensor.inner_tmul,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, hw]
    simp

/-- Isometries `σ n ⊗ 1` with orthogonal ranges that span `E ⊗̂ G` come from isometries `σ n` with
the same property. -/
private theorem relations_of_map_one [Nontrivial G] (W : H ≃ₗᵢ[ℂ] E ⊗̂ G) {s : ℕ → H →L[ℂ] H}
    (hs : ∀ m n, star (s m) * s n = if m = n then 1 else 0)
    (hsum : ∀ ξ, HasSum (fun n ↦ s n (star (s n) ξ)) ξ) {σ : ℕ → E →L[ℂ] E}
    (hσ : ∀ n, W.conjStarAlgEquiv (s n) = HilbertTensor.map (σ n) 1) :
    (∀ m n, star (σ m) * σ n = if m = n then 1 else 0) ∧
      ∀ x, HasSum (fun n ↦ σ n (star (σ n) x)) x := by
  obtain ⟨w, hw⟩ := exists_norm_eq G zero_le_one
  have hmul (m n : ℕ) : W.conjStarAlgEquiv (star (s m) * s n) =
      HilbertTensor.map (star (σ m) * σ n) 1 := by
    rw [map_mul, map_star, hσ, hσ, HilbertTensor.star_map, HilbertTensor.map_mul_map, star_one,
      one_mul]
  constructor
  · intro m n
    ext x
    rw [← slice_map_one hw, ← hmul, hs]
    split_ifs
    · rw [map_one, ← HilbertTensor.map_one, slice_map_one hw]
    · simp
  · intro x
    have h := (hsum (W.symm (tmul x w))).mapL
      (adjoint (tmul.flip w) ∘L (W : H →L[ℂ] E ⊗̂ G))
    have h₁ : (adjoint (tmul.flip w) ∘L (W : H →L[ℂ] E ⊗̂ G)) (W.symm (tmul x w)) = x := by
      change adjoint (tmul.flip w) (W (W.symm (tmul x w))) = x
      rw [W.apply_symm_apply]
      simpa using slice_map_one hw (1 : E →L[ℂ] E) x
    have h₂ (n : ℕ) : (adjoint (tmul.flip w) ∘L (W : H →L[ℂ] E ⊗̂ G))
        (s n (star (s n) (W.symm (tmul x w)))) = σ n (star (σ n) x) := by
      change adjoint (tmul.flip w) (W.conjStarAlgEquiv (s n * star (s n)) (tmul x w)) = _
      rw [map_mul, map_star, hσ, HilbertTensor.star_map, HilbertTensor.map_mul_map, star_one,
        one_mul, slice_map_one hw]
      rfl
    simpa only [h₁, h₂] using h

/-- A nonzero space with infinitely many isometries with orthogonal ranges has infinite
dimension. -/
private theorem not_finiteDimensional_of_isometries [Nontrivial E] {σ : ℕ → E →L[ℂ] E}
    (hσ : ∀ m n, star (σ m) * σ n = if m = n then 1 else 0) : ¬FiniteDimensional ℂ E := fun _ ↦ by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have ho : Orthonormal ℂ fun n ↦ σ n x := orthonormal_iff_ite.mpr fun m n ↦ by
    rw [← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, hσ]
    split_ifs <;> simp [inner_self_eq_norm_sq_to_K, hx]
  exact not_finite_iff_infinite.mpr inferInstance ho.linearIndependent.finite

omit [CompleteSpace H] [CompleteSpace E] [CompleteSpace G] in
/-- The first factor of a tensor product that is unitarily equivalent to a separable space is
separable. -/
private theorem separableSpace_left [SeparableSpace H] [Nontrivial G] (W : H ≃ₗᵢ[ℂ] E ⊗̂ G) :
    SeparableSpace E := by
  obtain ⟨w, hw⟩ := exists_norm_eq G zero_le_one
  let j : E →ₗᵢ[ℂ] H := W.symm.toLinearIsometry.comp
    ⟨(tmul.flip w).toLinearMap, fun x ↦ by simp [hw]⟩
  have := UniformSpace.secondCountable_of_separable H
  have := j.isometry.isEmbedding.secondCountableTopology
  infer_instance

/-- Absorption of the multiplicity: if `W` carries isometries `s n` with orthogonal ranges that span
`H` to `σ n ⊗ 1`, then the representation `α` with `W a W* = α ⊗ 1` is spatial on the operators `a`
that commute with all `s n`. -/
private theorem exists_equiv_left [SeparableSpace G] (hG : ¬FiniteDimensional ℂ G)
    (W : H ≃ₗᵢ[ℂ] E ⊗̂ G) {s : ℕ → H →L[ℂ] H} {σ : ℕ → E →L[ℂ] E}
    (hσs : ∀ n, W.conjStarAlgEquiv (s n) = HilbertTensor.map (σ n) 1)
    (hσ : ∀ m n, star (σ m) * σ n = if m = n then 1 else 0)
    (hsum : ∀ x, HasSum (fun n ↦ σ n (star (σ n) x)) x) :
    ∃ R : H ≃ₗᵢ[ℂ] E, ∀ (a : H →L[ℂ] H) (α : E →L[ℂ] E),
      W.conjStarAlgEquiv a = HilbertTensor.map α 1 → (∀ n, Commute a (s n)) →
        ∀ ξ, R (a ξ) = α (R ξ) := by
  obtain ⟨g⟩ := exists_hilbertBasis_nat ℂ G hG
  obtain ⟨V, hV⟩ := exists_absorbing_equiv g hσ hsum
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hG inferInstance
  obtain ⟨w, hw⟩ := exists_norm_eq G zero_le_one
  refine ⟨W.trans V, fun a α ha hc ξ ↦ ?_⟩
  have hcα (n : ℕ) : Commute α (σ n) := by
    have h := ((hc n).map W.conjStarAlgEquiv).eq
    rw [ha, hσs, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map] at h
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa only [one_mul, slice_map_one hw] using
      congrArg (fun T ↦ adjoint (tmul.flip w) (T (tmul x w))) h
  change V (W (a ξ)) = α (V (W ξ))
  rw [intertwines_of_conj_eq ha, hV α hcα]

omit [CompleteSpace E] [CompleteSpace G] in
/-- Exchanging the factors turns `1 ⊗ b` into `b ⊗ 1`. -/
private theorem conj_trans_comm {W : H ≃ₗᵢ[ℂ] E ⊗̂ G} {T : H →L[ℂ] H} {b : G →L[ℂ] G}
    (h : W.conjStarAlgEquiv T = HilbertTensor.map 1 b) :
    (W.trans HilbertTensor.comm).conjStarAlgEquiv T = HilbertTensor.map b 1 :=
  conj_eq_of_intertwines fun ξ ↦ by
    change HilbertTensor.comm (W (T ξ)) = _
    rw [intertwines_of_conj_eq h]
    exact DFunLike.congr_fun (HilbertTensor.comm_natural (1 : E →L[ℂ] E) b) (W ξ)

end tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The scalar case and the auxiliary arcs -/

/-- If every operator on `H` is a scalar and `H ≠ 0`, then `H` is unitarily equivalent to `H ⊗̂ H`,
and every such unitary carries `a b` to `a ⊗ b`. -/
private theorem exists_equiv_of_forall_scalar {Ω : H} (hΩ : ‖Ω‖ = 1)
    (h : ∀ T : H →L[ℂ] H, ∃ z : ℂ, T = z • 1) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a b, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b := by
  have hx (x : H) : ∃ z : ℂ, x = z • Ω := by
    obtain ⟨z, hz⟩ := h (InnerProductSpace.rankOne ℂ x Ω)
    exact ⟨z, by simpa [inner_self_eq_norm_sq_to_K, hΩ] using DFunLike.congr_fun hz Ω⟩
  have ho : Orthonormal ℂ fun _ : Unit ↦ Ω :=
    ⟨fun _ ↦ hΩ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  let g : HilbertBasis Unit ℂ H := HilbertBasis.mk ho fun x _ ↦ by
    obtain ⟨z, rfl⟩ := hx x
    exact Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ z (Submodule.subset_span ⟨(), rfl⟩))
  obtain ⟨V, -⟩ := exists_absorbing_equiv (E := H) g (σ := fun _ ↦ 1) (fun _ _ ↦ by simp)
    fun x ↦ by simp
  refine ⟨V.symm, fun a b ↦ ?_⟩
  obtain ⟨z, rfl⟩ := h a
  obtain ⟨t, rfl⟩ := h b
  have ht : HilbertTensor.map (1 : H →L[ℂ] H) (t • (1 : H →L[ℂ] H)) = t • 1 :=
    HilbertTensor.ext_tmul fun x y ↦ by simp
  rw [HilbertTensor.map_smul_left, ht, smul_mul_smul_comm, one_mul, map_smul, map_one, smul_smul]

/-- Two arcs with disjoint closures lie in larger arcs with the same property that leave room for an
auxiliary arc next to each of them. -/
private theorem exists_enlarged_arcs {I₁ I₂ : ProperArc}
    (h : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ L₁ L₂ J₁ J₂ : ProperArc, L₁.CompactlyInside L₂.compl ∧ I₁ ≤ L₁ ∧ J₁ ≤ L₁ ∧ I₂ ≤ L₂ ∧
      J₂ ≤ L₂ ∧ Disjoint (I₁ : Set (OnePoint ℝ)) J₁ ∧ Disjoint (I₂ : Set (OnePoint ℝ)) J₂ := by
  obtain ⟨a, b, hab, hb, rfl⟩ := I₁.exists_eq_ofTurnIoo
  rw [ProperArc.closure_ofTurnIoo] at h
  -- Cut the circle at `a`, which is not in the closure of `I₂`.
  obtain ⟨c, d, hac, hcd, hd, hI₂⟩ := I₂.turnArc_of_cut
    (disjoint_left.mp h (mem_image_of_mem _ (left_mem_Icc.mpr hab.le)))
  obtain rfl : I₂ = .ofTurnIoo c d hcd (by linarith) := ProperArc.ext hI₂
  rw [ProperArc.closure_ofTurnIoo] at h
  have hbc : b < c := by
    by_contra! hcb
    exact disjoint_left.mp h (mem_image_of_mem _ ⟨hac.le, hcb⟩)
      (mem_image_of_mem _ (left_mem_Icc.mpr hcd.le))
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, b + ε < c - ε ∧ d + ε < a - ε + 1 := by
    have h₁ := min_le_left (c - b) (a + 1 - d)
    have h₂ := min_le_right (c - b) (a + 1 - d)
    have h₃ : 0 < min (c - b) (a + 1 - d) := lt_min (by linarith) (by linarith)
    exact ⟨min (c - b) (a + 1 - d) / 4, by linarith, by linarith, by linarith⟩
  refine ⟨.ofTurnIoo (a - ε) (b + ε) (by linarith) (by linarith),
    .ofTurnIoo (c - ε) (d + ε) (by linarith) (by linarith),
    .ofTurnIoo b (b + ε) (by linarith) (by linarith),
    .ofTurnIoo (c - ε) c (by linarith) (by linarith), ?_,
    image_mono (Ioo_subset_Ioo (by linarith) (by linarith)),
    image_mono (Ioo_subset_Ioo (by linarith) le_rfl),
    image_mono (Ioo_subset_Ioo (by linarith) (by linarith)),
    image_mono (Ioo_subset_Ioo le_rfl (by linarith)),
    ProperArc.disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith),
    (ProperArc.disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)).symm⟩
  rw [ProperArc.CompactlyInside, ProperArc.coe_compl, interior_compl, ProperArc.closure_ofTurnIoo,
    ProperArc.closure_ofTurnIoo, subset_compl_iff_disjoint_right, disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have := circleTurnPoint_injOn_Ico (a - ε) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨hs.1, by linarith [hs.2]⟩ he
  linarith [hs.2, ht.1]

/-! ### The outputs -/

/-- A rotation covariant, strongly additive and Haag dual net on a separable space with the split
property is spatially split. `module: spatial-split-from-split-property.main` -/
theorem CircleNet.HasSplitProperty.hasSpatialSplit [SeparableSpace H]
    (A : CircleNet H) {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual) (hs : A.HasSplitProperty) :
    A.HasSpatialSplit := by
  intro I₁ I₂ hI
  by_cases hA : ∃ I : ProperArc, ∀ a ∈ A.algebras I, ∃ z : ℂ, a = z • 1
  · -- all arc algebras are scalar, and Haag duality makes the space one-dimensional
    obtain ⟨I, hI⟩ := hA
    have hsc := IsStronglyAdditive.forall_scalar_of_scalar A hR hadd I hI
    obtain ⟨W, hW⟩ := exists_equiv_of_forall_scalar A.vacuum_norm fun T ↦ hsc I.compl T (by
      rw [hHD, VonNeumannAlgebra.mem_commutant_iff]
      intro a ha
      obtain ⟨z, rfl⟩ := hI a ha
      simp)
    exact ⟨W, fun a _ b _ ↦ hW a b⟩
  push Not at hA
  have : Nontrivial H := ⟨A.vacuum, 0, norm_ne_zero_iff.mp (by simp [A.vacuum_norm])⟩
  obtain ⟨L₁, L₂, J₁, J₂, hL, hI₁, hJ₁, hI₂, hJ₂, hd₁, hd₂⟩ := exists_enlarged_arcs hI
  obtain ⟨s, hsJ, hs₁, hs₂⟩ := hs.exists_isometries A hA J₁
  obtain ⟨t, htJ, ht₁, ht₂⟩ := hs.exists_isometries A hA J₂
  obtain ⟨F, ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩, hLF, hFL⟩ := hs L₁ L₂.compl hL
  have hα (a : H →L[ℂ] H) (ha : a ∈ A.algebras L₁) :
      ∃ α : K₁ →L[ℂ] K₁, W.conjStarAlgEquiv a = HilbertTensor.map α 1 := (hW a).mp (hLF ha)
  have hβ (b : H →L[ℂ] H) (hb : b ∈ A.algebras L₂) :
      ∃ β : K₂ →L[ℂ] K₂, W.conjStarAlgEquiv b = HilbertTensor.map 1 β :=
    HilbertTensor.exists_eq_map_one_left fun c ↦ by
      have hc : W.conjStarAlgEquiv.symm (HilbertTensor.map c 1) ∈ F :=
        (hW _).mpr ⟨c, W.conjStarAlgEquiv.apply_symm_apply _⟩
      have h := (A.locality L₂.disjoint_compl b hb _ (hFL hc)).symm.map W.conjStarAlgEquiv
      rwa [W.conjStarAlgEquiv.apply_symm_apply] at h
  -- both factors are nonzero
  obtain ⟨hK₁, hK₂⟩ : Nontrivial K₁ ∧ Nontrivial K₂ := by
    have h1 : HilbertTensor.map (1 : K₁ →L[ℂ] K₁) (1 : K₂ →L[ℂ] K₂) ≠ 0 := by
      rw [HilbertTensor.map_one, ← map_one W.conjStarAlgEquiv]
      exact (map_ne_zero_iff _ (EquivLike.injective _)).mpr one_ne_zero
    rw [Ne, HilbertTensor.map_eq_zero_iff, not_or] at h1
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp h1.1
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp h1.2
    exact ⟨⟨_, _, hx⟩, ⟨_, _, hy⟩⟩
  -- the isometries on the two factors
  let W' : H ≃ₗᵢ[ℂ] K₂ ⊗̂ K₁ := W.trans HilbertTensor.comm
  choose σ hσ using fun n ↦ hα (s n) (A.algebras.monotone hJ₁ (hsJ n))
  choose τ hτ using fun n ↦ hβ (t n) (A.algebras.monotone hJ₂ (htJ n))
  have hτ' (n : ℕ) : W'.conjStarAlgEquiv (t n) = HilbertTensor.map (τ n) 1 := conj_trans_comm (hτ n)
  obtain ⟨hσ₁, hσ₂⟩ := relations_of_map_one W hs₁ hs₂ hσ
  obtain ⟨hτ₁, hτ₂⟩ := relations_of_map_one W' ht₁ ht₂ hτ'
  have := separableSpace_left W
  have := separableSpace_left W'
  obtain ⟨R₁, hR₁⟩ := exists_equiv_left (not_finiteDimensional_of_isometries hτ₁) W hσ hσ₁ hσ₂
  obtain ⟨R₂, hR₂⟩ := exists_equiv_left (not_finiteDimensional_of_isometries hσ₁) W' hτ' hτ₁ hτ₂
  obtain ⟨V, hV⟩ := exists_equiv_tensor R₁.symm R₂.symm
  refine ⟨W.trans V, fun a ha b hb ↦ conj_eq_of_intertwines fun ξ ↦ ?_⟩
  obtain ⟨α, hα⟩ := hα a (A.algebras.monotone hI₁ ha)
  obtain ⟨β, hβ⟩ := hβ b (A.algebras.monotone hI₂ hb)
  have hab : W.conjStarAlgEquiv (a * b) = HilbertTensor.map α β := by
    rw [map_mul, hα, hβ, HilbertTensor.map_mul_map, mul_one, one_mul]
  have h₁ := hR₁ a α hα fun n ↦ A.locality hd₁ a ha _ (hsJ n)
  have h₂ := hR₂ b β (conj_trans_comm hβ) fun n ↦ A.locality hd₂ b hb _ (htJ n)
  change V (W ((a * b) ξ)) = HilbertTensor.map a b (V (W ξ))
  rw [intertwines_of_conj_eq hab]
  refine hV α a β b (fun x ↦ ?_) (fun y ↦ ?_) _
  · rw [LinearIsometryEquiv.symm_apply_eq, h₁, R₁.apply_symm_apply]
  · rw [LinearIsometryEquiv.symm_apply_eq, h₂, R₂.apply_symm_apply]

/-- A strongly additive and Haag dual local Möbius-covariant net whose rotations come from a
trace-class heat is spatially split. The hypothesis `hDLR` is the theorem of D'Antoni, Longo and
Rădulescu that the trace class condition implies the split property, for the nets on `H` with such a
heat. `module: spatial-split-from-split-property.chiral` -/
theorem LocalMobiusNet.hasSpatialSplit_of_dynamics
    (hDLR : ∀ (B : LocalMobiusNet H) (Y : H →L[ℂ] H),
      NetDynamics B.vacuum (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y →
      (∀ t : ℝ, (B.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary Y t) →
        B.toCircleNet.HasSplitProperty)
    (A : LocalMobiusNet H) (X : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X)
    (hU : ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hHD : A.toCircleNet.IsHaagDual) :
    A.toCircleNet.HasSpatialSplit := by
  have := hX.separableSpace
  exact CircleNet.HasSplitProperty.hasSpatialSplit A.toCircleNet A.toCircleNet_isRotationCovariant
    hadd hHD (hDLR A X hX hU)

end CftAnyons
