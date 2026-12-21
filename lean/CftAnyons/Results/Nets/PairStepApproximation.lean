/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.HilbertTensorPow
public import CftAnyons.ForMathlib.ProjectedIsometryApproximation
public import CftAnyons.Results.Nets.AlphabetChart

/-! # Approximation of the parent isometries of a refinement circuit -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexConjugate lp ENNReal
open ContinuousLinearMap Filter

namespace CftAnyons

private def twoWords (β : Type*) : (ZMod 2 → β) ≃ β × β :=
  (Equiv.arrowCongr (ZMod.finEquiv 2).toEquiv.symm (Equiv.refl β)).trans (finTwoArrowEquiv β)

private theorem twoWords_apply {β : Type*} (w : ZMod 2 → β) :
    twoWords β w = (w 0, w 1) := rfl

private noncomputable def splitChildren (n : ℕ) [NeZero n] [NeZero (2 * n)] (β : Type*) :
    (ZMod (2 * n) → β) ≃ (Fin n → ZMod 2 → β) :=
  let p : ZMod n × Fin 2 ≃ ZMod (2 * n) := Equiv.ofBijective _ (binChildren_bijective n)
  let p' := (((ZMod.finEquiv n).toEquiv).prodCongr (ZMod.finEquiv 2).toEquiv.symm).trans p
  (Equiv.arrowCongr p'.symm (Equiv.refl β)).trans (Equiv.curry (Fin n) (ZMod 2) β)

private theorem twoWords_splitChildren {n : ℕ} [NeZero n] [NeZero (2 * n)]
    {β : Type*} (w : ZMod (2 * n) → β) (i : Fin n) :
    twoWords β (splitChildren n β w i) =
      (w (2 * ((ZMod.finEquiv n i).val : ZMod (2 * n))),
        w (2 * ((ZMod.finEquiv n i).val : ZMod (2 * n)) + 1)) := by
  rw [twoWords_apply]
  change (w (2 * _ + (0 : ℕ)), w (2 * _ + (1 : ℕ))) = _
  simp

-- heartbeats: elaborating the tensor and finite basis comparisons requires dependent coercions.
set_option maxHeartbeats 1000000 in
-- Several basis comparisons refer to the same parent and child word types.
/-- `module: pair-step-approximation.pair` -/
theorem exists_spin_pair_step {β β' E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [CompleteSpace E'] [Countable β'] {n m : ℕ} [NeZero n] [NeZero m]
    {hm : m = 2 * n} {depth width : ℕ} {b : HilbertBasis (ZMod n → β) ℂ E}
    {b' : HilbertBasis (ZMod m → β') ℂ E'} (V : BinCircuit n m hm b b' depth width)
    {d : ℕ} (σ : Fin d ↪ β) (e : SpinWords n d →L[ℂ] E)
    (he : ∀ v, e (spinWordBasis n d v) = b (σ ∘ v)) (he1 : e† ∘L e = 1)
    (G : ℕ → Finset β') (hG : Monotone G) (hGβ : ∀ x, ∃ j, x ∈ G j)
    (d' : ℕ → ℕ) (σ' : ∀ j, Fin (d' j) ↪ β') (hσ' : ∀ j, Set.range (σ' j) = G j)
    (e' : ∀ j, SpinWords m (d' j) →L[ℂ] E')
    (he' : ∀ j v, e' j (spinWordBasis m (d' j) v) = b' (σ' j ∘ v))
    (he'1 : ∀ j, (e' j)† ∘L e' j = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ (c : ZMod n → Fin d → Fin (d' j) × Fin (d' j) → ℂ)
      (W : SpinWords n d →L[ℂ] SpinWords m (d' j)),
      (∀ p a a', HasSum (fun x ↦ conj (c p a x) * c p a' x) (if a = a' then 1 else 0)) ∧
      (∀ (w : ZMod n → Fin d) (w' : ZMod m → Fin (d' j)),
        ⟪spinWordBasis m (d' j) w', W (spinWordBasis n d w)⟫_ℂ =
          ∏ p, c p (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1))) ∧
      ‖e' j ∘L W - V.pairOp ∘L e‖ ≤ ε := by
  classical
  subst m
  let D := ℓ²(ZMod 2 → β', ℂ)
  let bD : HilbertBasis (ZMod 2 → β') ℂ D := .ofRepr (LinearIsometryEquiv.refl ℂ D)
  let b₀ := EuclideanSpace.basisFun (Fin d) ℂ
  let column (p : ZMod n) (a : Fin d) : D := by
    refine ⟨fun x ↦ V.pair p (σ a) (twoWords β' x), memℓp_gen ?_⟩
    have hs := (V.hasSum_pair p (σ a) (σ a)).summable
    have hr := Complex.reCLM.summable hs
    have hsq : Summable (fun x ↦ ‖V.pair p (σ a) x‖ ^ (2 : ℝ≥0∞).toReal) := by
      simpa only [Complex.reCLM_apply, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using hr
    exact hsq.comp_injective (twoWords β').injective
  have hcol (p : ZMod n) : Orthonormal ℂ (column p) := by
    rw [orthonormal_iff_ite]
    intro a a'
    apply (lp.hasSum_inner (column p a) (column p a')).unique
    have hs := (twoWords β').hasSum_iff.mpr (V.hasSum_pair p (σ a) (σ a'))
    change HasSum (fun x ↦ ⟪V.pair p (σ a) (twoWords β' x),
      V.pair p (σ a') (twoWords β' x)⟫_ℂ) _
    simpa only [RCLike.inner_apply, mul_comm, Function.comp_def, σ.injective.eq_iff] using hs
  let M (p : ZMod n) : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] D :=
    b₀.toBasis.constr ℂ (column p)
  have hM (p : ZMod n) (a : Fin d) : M p (b₀ a) = column p a :=
    b₀.toBasis.constr_basis ℂ _ a
  have hMorth (p : ZMod n) : Orthonormal ℂ (M p ∘ b₀.toBasis) := by
    change Orthonormal ℂ (fun a ↦ M p (b₀ a))
    simpa only [hM] using hcol p
  let J (p : ZMod n) : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] D :=
    (M p).isometryOfOrthonormal (v := b₀.toBasis) b₀.orthonormal (hMorth p)
  let A (p : ZMod n) := (J p).toContinuousLinearMap
  have hAc (p : ZMod n) (a : Fin d) : A p (b₀ a) = column p a := hM p a
  have hA (p : ZMod n) : (A p)† ∘L A p = 1 := (J p).adjoint_comp_self
  let Q (j : ℕ) := alphabetProjection bD (G j : Set β')
  have hmono : Monotone (fun j ↦ (G j : Set β')) := fun i j h ↦ hG h
  have hcover : ⋃ j, (G j : Set β') = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hGβ x)
  have hy (p : ZMod n) := exists_projected_isometries (A p) (hA p) Q
    (fun j ↦ isStarProjection_alphabetProjection _ _) (tendsto_alphabetProjection bD hmono hcover)
  choose Y hY hYiso hYlim using hy
  let q := splitChildren n β'
  obtain ⟨T, hT⟩ := b'.exists_isometryEquiv_of_equiv (bD.tensorPow n) q
  let p (i : Fin n) : ZMod n := ZMod.finEquiv n i
  have hproduct (x : Fin n → D) (w' : ZMod (2 * n) → β') :
      ⟪b' w', T.symm (HilbertTensorPow.ptmul x)⟫_ℂ =
        ∏ i, ⟪bD (q w' i), x i⟫_ℂ := by
    rw [← T.inner_map_map, T.apply_symm_apply, hT, HilbertBasis.tensorPow_apply,
      HilbertTensorPow.inner_ptmul]
    rfl
  let B₀ := EuclideanSpace.basisFun (ZMod n → Fin d) ℂ
  let vector (j : ℕ) (w : ZMod n → Fin d) : E' :=
    T.symm (HilbertTensorPow.ptmul (fun i ↦ Y (p i) j (b₀ (w (p i)))))
  let B (j : ℕ) : SpinWords n d →L[ℂ] E' :=
    (B₀.toBasis.constr ℂ (vector j)).toContinuousLinearMap
  have hB (j : ℕ) (w : ZMod n → Fin d) :
      B j (spinWordBasis n d w) =
        T.symm (HilbertTensorPow.ptmul (fun i ↦ Y (p i) j (b₀ (w (p i))))) := by
    have hw : spinWordBasis n d w = B₀.toBasis w := by
      simp only [spinWordBasis, OrthonormalBasis.coe_toHilbertBasis,
        OrthonormalBasis.coe_toBasis, B₀]
    rw [hw]
    exact B₀.toBasis.constr_basis ℂ (vector j) w
  have hrepr (x : D) (v : ZMod 2 → β') : ⟪bD v, x⟫_ℂ = x v :=
    (bD.repr_apply_apply x v).symm
  have hlimit (w : ZMod n → Fin d) :
      T.symm (HilbertTensorPow.ptmul (fun i ↦ A (p i) (b₀ (w (p i))))) =
        (V.pairOp ∘L e) (spinWordBasis n d w) := by
    apply b'.repr.injective
    apply lp.ext
    funext w'
    simp only [HilbertBasis.repr_apply_apply, hproduct, hAc, hrepr, comp_apply, he, V.inner_pairOp]
    apply Fintype.prod_equiv (ZMod.finEquiv n).toEquiv
    intro i
    change V.pair (p i) (σ (w (p i))) (twoWords β' (q w' i)) = _
    rw [twoWords_splitChildren]
    rfl
  have hBlim (w : ZMod n → Fin d) :
      Tendsto (fun j ↦ B j (spinWordBasis n d w)) atTop
        (𝓝 ((V.pairOp ∘L e) (spinWordBasis n d w))) := by
    rw [← hlimit w]
    simp only [hB]
    exact (T.symm.continuous.tendsto _).comp
      ((HilbertTensorPow.continuous_ptmul.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i ↦ hYlim (p i) (b₀ (w (p i)))))
  have hBstrong (x : SpinWords n d) :
      Tendsto (fun j ↦ B j x) atTop (𝓝 ((V.pairOp ∘L e) x)) := by
    have hx : ∑ w, ⟪B₀ w, x⟫_ℂ • spinWordBasis n d w = x := by
      simpa only [spinWordBasis, OrthonormalBasis.coe_toHilbertBasis] using B₀.sum_repr' x
    have ht := tendsto_finsetSum Finset.univ fun w _ ↦ (hBlim w).const_smul ⟪B₀ w, x⟫_ℂ
    simpa only [← map_smul, ← map_sum, hx] using ht
  have hnorm : Tendsto (fun j ↦ ‖B j - V.pairOp ∘L e‖) atTop (𝓝 0) := by
    simpa only [one_def, comp_id] using
      ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range B (V.pairOp ∘L e)
        hBstrong (1 : SpinWords n d →L[ℂ] SpinWords n d)
  let P (j : ℕ) := alphabetProjection b' (G j : Set β')
  have hP (j : ℕ) : e' j ∘L (e' j)† = P j := by
    obtain ⟨k, -, hk, hk'⟩ := alphabet_chart b' (σ' j)
    have heq : e' j = k := wordBasis_ext (b := spinWordBasis (2 * n) (d' j))
      fun v ↦ (he' j v).trans (hk' v).symm
    rw [heq, hk, hσ']
  have htail := ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range P 1
    (fun x ↦ by simpa only [one_apply_eq_self] using
      tendsto_alphabetProjection b' hmono hcover x) (V.pairOp ∘L e)
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [eventually_all.mpr hYiso, hnorm.eventually_lt_const hhalf,
    htail.eventually_lt_const hhalf] with j hj hj₁ hj₂
  let emb (x : Fin (d' j) × Fin (d' j)) :=
    (twoWords β').symm (σ' j x.1, σ' j x.2)
  have hemb : Function.Injective emb := by
    intro x y h
    have h' := (twoWords β').symm.injective h
    exact Prod.ext ((σ' j).injective (congrArg Prod.fst h'))
      ((σ' j).injective (congrArg Prod.snd h'))
  let c (p : ZMod n) (a : Fin d) (x : Fin (d' j) × Fin (d' j)) :=
    ⟪bD (emb x), Y p j (b₀ a)⟫_ℂ
  let W := (e' j)† ∘L B j
  refine ⟨c, W, ?_, ?_, ?_⟩
  · intro p a a'
    have hinner := (Y p j).inner_map_map_iff_adjoint_comp_self.mpr (hj p) (b₀ a) (b₀ a')
    have hs := bD.hasSum_inner_mul_inner (Y p j (b₀ a)) (Y p j (b₀ a'))
    rw [hinner, orthonormal_iff_ite.mp b₀.orthonormal] at hs
    have hz (v : ZMod 2 → β') (hv : v ∉ Set.range emb) :
        ⟪bD v, Y p j (b₀ a')⟫_ℂ = 0 := by
      have hv' : ¬ ∀ i, v i ∈ (G j : Set β') := by
        intro h
        obtain ⟨x, hx⟩ := (hσ' j).symm ▸ h 0
        obtain ⟨y, hy⟩ := (hσ' j).symm ▸ h 1
        apply hv
        refine ⟨(x, y), (twoWords β').injective ?_⟩
        simp only [emb, Equiv.apply_symm_apply, twoWords_apply, hx, hy]
      have hQadj : (Q j)† = Q j :=
        (isStarProjection_alphabetProjection bD (G j : Set β')).isSelfAdjoint.adjoint_eq
      rw [← DFunLike.congr_fun (hY p j) (b₀ a'), comp_apply, ← hQadj, adjoint_inner_right]
      simp only [Q, alphabetProjection_apply_basis, ite_eq_right hv', inner_zero_left]
    have hz' (v : ZMod 2 → β') (hv : v ∉ Set.range emb) :
        ⟪Y p j (b₀ a), bD v⟫_ℂ * ⟪bD v, Y p j (b₀ a')⟫_ℂ = 0 := by
      rw [hz v hv, mul_zero]
    have hterms : (fun x ↦ conj (c p a x) * c p a' x) =
        (fun v ↦ ⟪Y p j (b₀ a), bD v⟫_ℂ * ⟪bD v, Y p j (b₀ a')⟫_ℂ) ∘ emb := by
      funext x
      have hconj : conj (c p a x) = ⟪Y p j (b₀ a), bD (emb x)⟫_ℂ :=
        inner_conj_symm (𝕜 := ℂ) (E := D) _ _
      rw [hconj]
      rfl
    rw [hterms]
    exact (hemb.hasSum_iff hz').mpr hs
  · intro w w'
    rw [show W = (e' j)† ∘L B j from rfl, comp_apply, adjoint_inner_right, he', hB, hproduct]
    apply Fintype.prod_equiv (ZMod.finEquiv n).toEquiv
    intro i
    have heq : q (σ' j ∘ w') i =
        emb (w' (2 * ((p i).val : ZMod (2 * n))), w' (2 * ((p i).val : ZMod (2 * n)) + 1)) := by
      apply (twoWords β').injective
      rw [twoWords_splitChildren]
      simp only [emb, Equiv.apply_symm_apply, Function.comp_apply, p]
    rw [heq]
    rfl
  · have halg : e' j ∘L W - V.pairOp ∘L e =
        P j ∘L (B j - V.pairOp ∘L e) + (P j - 1) ∘L (V.pairOp ∘L e) := by
      change e' j ∘L ((e' j)† ∘L B j) - _ = _
      rw [← comp_assoc, hP, comp_sub, sub_comp, one_def, id_comp]
      abel
    rw [halg]
    have hcontract : ‖P j ∘L (B j - V.pairOp ∘L e)‖ ≤ ‖B j - V.pairOp ∘L e‖ :=
      (opNorm_comp_le _ _).trans (by
        have hPnorm : ‖P j‖ ≤ 1 :=
          (isStarProjection_alphabetProjection b' (G j : Set β')).norm_le _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hPnorm (norm_nonneg
          (B j - V.pairOp ∘L e)))
    exact (norm_add_le _ _).trans (by linarith)

end CftAnyons
