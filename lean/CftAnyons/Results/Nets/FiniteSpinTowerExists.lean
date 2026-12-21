/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Results.Nets.AlphabetChart
public import CftAnyons.Results.Nets.CovariantPolarCode
public import CftAnyons.Results.Nets.CutoffBands
public import CftAnyons.Results.Nets.FiniteCircuitApproximation
public import CftAnyons.Results.Nets.FiniteCodeComparison
public import CftAnyons.Results.Nets.FullOutputLifts
public import CftAnyons.Results.Nets.SpinEnergy
public import CftAnyons.Results.Nets.UniformSubspaceCutoff

/-! # Finite spin towers from cyclic vector codes -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

private noncomputable def tolerance (k : ℕ) : ℝ := (1 / 2) ^ (k + 8)

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

private theorem tolerance_lt_one (k : ℕ) : tolerance k < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private theorem summable_tolerance : Summable tolerance := by
  exact (summable_nat_add_iff 8).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem exists_alphabet_exhaustion (β : Type) [Countable β] :
    ∃ G : ℕ → Finset β, Monotone G ∧ ∀ x, ∃ j, x ∈ G j := by
  obtain ⟨f, hf⟩ := exists_injective_nat β
  refine ⟨fun j ↦ (Finset.range j).preimage f hf.injOn, ?_, ?_⟩
  · intro i j hij
    exact Finset.monotone_preimage hf (Finset.range_mono hij)
  · intro x
    exact ⟨f x + 1, Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩

private structure AlphabetChart (C : CyclicVectorCode A R) (k : ℕ) (G : Finset (C.β k)) where
  σ : Fin G.card ↪ C.β k
  range_σ : Set.range σ = G
  e : SpinWords (C.n k) G.card →L[ℂ] C.𝒟 k
  adjoint_comp : e† ∘L e = 1
  comp_adjoint : e ∘L e† = alphabetProjection (C.basis k) G
  apply_basis : ∀ v, e (spinWordBasis (C.n k) G.card v) = C.basis k (σ ∘ v)

private noncomputable def chart (C : CyclicVectorCode A R) (k : ℕ) (G : Finset (C.β k)) :
    AlphabetChart C k G := by
  let σ : Fin G.card ↪ C.β k := G.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hσ : Set.range σ = G := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (G.equivFin.symm v).property
    · intro hx
      exact ⟨G.equivFin ⟨x, hx⟩, congrArg Subtype.val (G.equivFin.symm_apply_apply ⟨x, hx⟩)⟩
  let he := alphabet_chart (C.basis k) σ
  exact ⟨σ, hσ, he.choose, he.choose_spec.1, hσ ▸ he.choose_spec.2.1, he.choose_spec.2.2⟩

private theorem eventually_alphabet_cutoff (C : CyclicVectorCode A R) (k : ℕ)
    (P : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range P.toLinearMap)]
    (G : ℕ → Finset (C.β k)) (hG : Monotone G) (hcover : ∀ x, ∃ j, x ∈ G j) :
    ∀ᶠ j in atTop, ‖(1 - alphabetProjection (C.basis k) (G j)) ∘L C.code k ∘L P‖ ≤ tolerance k := by
  let Q (j : ℕ) := alphabetProjection (C.basis k) (G j)
  have hQ : ∀ ψ, Tendsto (fun j ↦ Q j ψ) atTop (𝓝 ψ) :=
    tendsto_alphabetProjection (C.basis k) (fun _ _ hij ↦ hG hij)
      (Set.iUnion_eq_univ_iff.mpr hcover)
  have : FiniteDimensional ℂ (LinearMap.range (C.code k ∘L P).toLinearMap) := by
    change FiniteDimensional ℂ (LinearMap.range ((C.code k).toLinearMap ∘ₗ P.toLinearMap))
    rw [LinearMap.range_comp]
    infer_instance
  obtain ⟨m, hm⟩ := exists_norm_one_sub_comp_le Q hQ (C.code k ∘L P) _ (tolerance_pos k)
  filter_upwards [eventually_ge_atTop m] with j hj
  have hproj (i : ℕ) : IsStarProjection (Q i) :=
    isStarProjection_alphabetProjection (C.basis k) (G i)
  have hsmall : Q m ∘L Q j = Q m := alphabetProjection_comp_of_subset (C.basis k) (hG hj)
  have hlarge : Q j ∘L Q m = Q m := by
    have h := congrArg adjoint hsmall
    rw [adjoint_comp, ← star_eq_adjoint, ← star_eq_adjoint,
      (hproj j).isSelfAdjoint.star_eq, (hproj m).isSelfAdjoint.star_eq] at h
    exact h
  have heq : (1 - Q j) ∘L (1 - Q m) = 1 - Q j := by
    simp only [comp_sub, sub_comp, hlarge, one_def, comp_id, id_comp,
      sub_self, sub_zero]
  change ‖(1 - Q j) ∘L (C.code k ∘L P)‖ ≤ _
  rw [← heq, comp_assoc]
  exact (opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (hproj j).one_sub.norm_le (norm_nonneg _)).trans
      (by simpa only [one_mul] using hm))

private theorem exists_alphabet_refinements (C : CyclicVectorCode A R) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ k, FiniteDimensional ℂ (LinearMap.range (P k).toLinearMap)) :
    ∃ (G : ∀ k, Finset (C.β k)) (L : ∀ k, BinCircuit (C.n k) (C.n (k + 1)) (C.n_succ k)
      (spinWordBasis (C.n k) (G k).card) (spinWordBasis (C.n (k + 1)) (G (k + 1)).card)
      C.depth C.width),
      (∀ k, ‖(1 - alphabetProjection (C.basis k) (G k)) ∘L C.code k ∘L P k‖ ≤ tolerance k) ∧
      ∀ k, ‖(chart C (k + 1) (G (k + 1))).e ∘L (L k).op -
        (C.circuit k).op ∘L (chart C k (G k)).e‖ ≤ tolerance k := by
  have := C.countable
  choose G hG hcover using fun k ↦ exists_alphabet_exhaustion (C.β k)
  have hcut k := eventually_alphabet_cutoff C k (P k) (G k) (hG k) (hcover k)
  let χ k j := chart C k (G k j)
  have hnext (k i : ℕ) : ∀ᶠ j in atTop,
      ∃ L : BinCircuit (C.n k) (C.n (k + 1)) (C.n_succ k)
        (spinWordBasis (C.n k) (G k i).card) (spinWordBasis (C.n (k + 1)) (G (k + 1) j).card)
        C.depth C.width,
      ‖(χ (k + 1) j).e ∘L L.op - (C.circuit k).op ∘L (χ k i).e‖ ≤ tolerance k :=
    exists_spin_circuit_approx (C.circuit k) (χ k i).σ (χ k i).e (χ k i).apply_basis
      (χ k i).adjoint_comp (G (k + 1)) (hG (k + 1)) (hcover (k + 1)) _
      (fun j ↦ (χ (k + 1) j).σ) (fun j ↦ (χ (k + 1) j).range_σ)
      (fun j ↦ (χ (k + 1) j).e) (fun j ↦ (χ (k + 1) j).apply_basis)
      (fun j ↦ (χ (k + 1) j).adjoint_comp) _ (tolerance_pos k)
  choose next hnext using fun k i ↦ ((hcut (k + 1)).and (hnext k i)).exists
  obtain ⟨j₀, hj₀⟩ := (hcut 0).exists
  let j : ℕ → ℕ := Nat.rec j₀ next
  have hj k : ‖(1 - alphabetProjection (C.basis k) (G k (j k))) ∘L C.code k ∘L P k‖ ≤
      tolerance k := by
    cases k with
    | zero => exact hj₀
    | succ k => exact (hnext k (j k)).1
  choose L hL using fun k ↦ (hnext k (j k)).2
  exact ⟨fun k ↦ G k (j k), L, hj, hL⟩

private theorem norm_le_one_of_isometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (M : E →L[ℂ] F) (hM : M† ∘L M = 1) : ‖M‖ ≤ 1 :=
  M.opNorm_le_bound zero_le_one fun x ↦ by
    rw [M.norm_map_iff_adjoint_comp_self.mpr hM x, one_mul]

private theorem alphabet_card_pos (C : CyclicVectorCode A R) (k : ℕ)
    (P : H →L[ℂ] H) (hP : P A.vacuum = A.vacuum) (hΩ : ‖A.vacuum‖ = 1)
    (G : Finset (C.β k))
    (hcut : ‖(1 - alphabetProjection (C.basis k) G) ∘L C.code k ∘L P‖ ≤ tolerance k) :
    0 < G.card := by
  classical
  by_contra! h
  have hG := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hQ : alphabetProjection (C.basis k) (G : Set (C.β k)) = 0 := by
    apply wordBasis_ext (b := C.basis k)
    intro w
    rw [alphabetProjection_apply_basis, ite_eq_right, zero_apply]
    intro hw
    simpa [hG] using hw 0
  have hb := ((1 - alphabetProjection (C.basis k) (G : Set (C.β k))) ∘L
    C.code k ∘L P).le_opNorm A.vacuum
  rw [hQ, sub_zero, comp_apply, one_apply_eq_self, comp_apply, hP,
    (C.code k).norm_map_iff_adjoint_comp_self.mpr (C.adjoint_comp_code k), hΩ, mul_one] at hb
  rw [hQ, sub_zero] at hcut
  exact (tolerance_lt_one k).not_ge (hb.trans hcut)

private theorem binShift_mem_unitary {n : ℕ} {β E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {b : HilbertBasis (ZMod n → β) ℂ E} {S : E →L[ℂ] E} (hS : IsBinShift b S) :
    S ∈ unitary (E →L[ℂ] E) :=
  Unitary.mem_iff.mpr ⟨hS.adjoint_comp, hS.comp_adjoint⟩

private structure SpinEncoding (C : CyclicVectorCode A R) (k : ℕ) (G : Finset (C.β k))
    (P : H →L[ℂ] H) where
  T : H →L[ℂ] SpinWords (C.n k) G.card
  adjoint_comp : T† ∘L T = P
  shift : SpinWords (C.n k) G.card →L[ℂ] SpinWords (C.n k) G.card
  isBinShift : IsBinShift (spinWordBasis (C.n k) G.card) shift
  shift_comp : shift ∘L T = T ∘L (R (1 / C.n k) : H →L[ℂ] H)
  error_le : ‖(chart C k G).e ∘L T - C.code k ∘L P‖ ≤ 2 * tolerance k

private noncomputable def spinEncoding (C : CyclicVectorCode A R) (k : ℕ)
    (G : Finset (C.β k)) (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hRP : (R (1 / C.n k) : H →L[ℂ] H) ∘L P = P ∘L (R (1 / C.n k) : H →L[ℂ] H))
    (hcut : ‖(1 - alphabetProjection (C.basis k) G) ∘L C.code k ∘L P‖ ≤ tolerance k) :
    SpinEncoding C k G P := by
  let Q := alphabetProjection (C.basis k) (G : Set (C.β k))
  let χ := chart C k G
  let h := exists_covariant_polar_code (C.code k) (C.adjoint_comp_code k) P hP Q
    (isStarProjection_alphabetProjection _ _) _ (tolerance_pos k).le (tolerance_lt_one k) hcut
    (R (1 / C.n k)) (C.shift k) (R (1 / C.n k)).property
    (binShift_mem_unitary (C.isBinShift k)) (C.shift_comp_code k) hRP
    ((C.isBinShift k).commute_alphabetProjection _).eq
  let U := h.choose
  have ⟨hU, hQU, hSU, herr⟩ := h.choose_spec
  let T := χ.e† ∘L U
  have heT : χ.e ∘L T = U := by
    rw [show χ.e ∘L T = (χ.e ∘L χ.e†) ∘L U from (comp_assoc _ _ _).symm, χ.comp_adjoint]
    exact hQU
  let hs := exists_spin_shift (C.n k) G.card
  let S := hs.choose
  have hS : IsBinShift (spinWordBasis (C.n k) G.card) S := hs.choose_spec
  have hSe := shift_comp_chart (C.basis k) χ.σ χ.e χ.apply_basis (C.shift k)
    (C.isBinShift k) S hS
  refine ⟨T, ?_, S, hS, ?_, ?_⟩
  · change (χ.e† ∘L U)† ∘L T = P
    rw [adjoint_comp, adjoint_adjoint, comp_assoc, heT]
    exact hU
  · have hs' : χ.e ∘L (S ∘L T) = χ.e ∘L (T ∘L (R (1 / C.n k) : H →L[ℂ] H)) := by
      rw [← comp_assoc χ.e S, ← hSe, comp_assoc, ← comp_assoc χ.e T, heT]
      exact hSU
    simpa only [← comp_assoc, χ.adjoint_comp, one_def, id_comp]
      using congrArg (fun M ↦ χ.e† ∘L M) hs'
  · change ‖χ.e ∘L T - C.code k ∘L P‖ ≤ _
    rw [heT]
    refine herr.trans ?_
    rw [pow_two, two_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (tolerance_pos k).le (tolerance_lt_one k).le)

private theorem stripUnitary_comp_heat_comm (X : H →L[ℂ] H)
    (hX : 0 ≤ X) (hinj : Function.Injective X) (t : ℝ) :
    stripUnitary X t ∘L X = X ∘L stripUnitary X t := by
  let U := stripUnitary X t
  have hsa := IsSelfAdjoint.of_nonneg hX
  have hd : DenseRange X := by
    change Dense ((LinearMap.range X.toLinearMap : Submodule ℂ H) : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      hsa.isStarNormal.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hUX := stripUnitary_comp X t (exists_stripUnitary X t)
  have hc : Commute (U ∘L X) X := by
    change Commute (stripUnitary X t ∘L X) X
    rw [hUX]
    simpa only [cfc_id ℂ X hsa.isStarNormal] using
      cfc_commute_cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) id X
  have hc' : (U ∘L X) ∘L X = (X ∘L U) ∘L X := by
    rw [comp_assoc X U X]
    exact hc.eq
  apply DFunLike.coe_injective
  apply Continuous.ext_on hd (U ∘L X).continuous (X ∘L U).continuous
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hc' x

private theorem spinEncoding_comp (C : CyclicVectorCode A R) (k : ℕ) (G : Finset (C.β k))
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (E : SpinEncoding C k G P) :
    E.T ∘L P = E.T := by
  apply ContinuousLinearMap.ext
  intro x
  change E.T (P x) = E.T x
  rw [← sub_eq_zero, ← map_sub]
  have hx : P x - x ∈ E.T.ker := by
    rw [← E.T.ker_adjoint_comp_self, E.adjoint_comp]
    change P (P x - x) = 0
    rw [map_sub, ← comp_apply]
    change (P * P) x - P x = 0
    rw [hP.isIdempotentElem.eq, sub_self]
  exact hx

private theorem tendsto_bins (C : CyclicVectorCode A R) : Tendsto C.n atTop atTop := by
  have hn (k : ℕ) : 2 ^ k ≤ C.n k := by
    induction k with
    | zero => exact Nat.pos_of_ne_zero (NeZero.ne _)
    | succ k ih =>
      rw [C.n_succ, pow_succ']
      exact Nat.mul_le_mul_left _ ih
  exact tendsto_atTop_mono hn (tendsto_pow_atTop_atTop_of_one_lt (by decide))

/-- Construct a finite spin tower with the bin counts and circuit bounds of the code.
`module: finite-spin-tower-exists.exists` -/
theorem exists_finiteSpinTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X) (C : CyclicVectorCode A R) :
    ∃ F : FiniteSpinTower A R X, F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X ∘L F.P k = F.P k ∘L X) ∧ ∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k := by
  have htrace : extendedTraceNorm X ≠ ⊤ := by
    simpa only [CFC.rpow_one X hX.nonneg] using hX.extendedTraceNorm_rpow_ne_top 1 one_pos
  obtain ⟨r, hranti, hrzero, hr⟩ :=
    exists_strictAnti_band_thresholds X hX.nonneg hX.le_one htrace (fun _ ↦ 1) (fun _ ↦ one_pos)
  let P k := energyBand X (r k)
  have hband k := energyBand_isStarProjection_finiteDimensional X hX.nonneg htrace (r k)
    (hr k).1 (hr k).2.2
  have hproj k : IsStarProjection (P k) := (hband k).1
  have hnest k : P (k + 1) ∘L P k = P k :=
    energyBand_comp_energyBand_of_le X _ _ (hr k).2.2 (hr (k + 1)).2.2
      (hranti (Nat.lt_succ_self k)).le
  have hPv k : P k A.vacuum = A.vacuum :=
    energyBand_apply_of_fixed X hX.nonneg _ (hr k).2.1 (hr k).2.2 _ hX.apply_vacuum
  have hPlim ξ : Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ) :=
    tendsto_energyBand_apply X hX.nonneg hX.injective r (fun k ↦ ⟨(hr k).1, (hr k).2.2⟩) hrzero ξ
  have hRP k x : (R x : H →L[ℂ] H) ∘L P k = P k ∘L (R x : H →L[ℂ] H) :=
    comp_energyBand_comm X (r k) (R x) (hX.rotation_comp x)
  obtain ⟨G, L, hcut, hL⟩ := exists_alphabet_refinements C P (fun k ↦ (hband k).2)
  let d k := (G k).card
  have hd k : 0 < d k := alphabet_card_pos C k (P k) (hPv k) hX.norm_vacuum (G k) (hcut k)
  let χ k := chart C k (G k)
  let E k := spinEncoding C k (G k) (P k) (hproj k) (hRP k _) (hcut k)
  let T k := (E k).T
  have hT k : (T k)† ∘L T k = P k := (E k).adjoint_comp
  have hTP k : T k ∘L P k = T k := spinEncoding_comp C k (G k) (P k) (hproj k) (E k)
  have hPT k : P k ∘L (T k)† = (T k)† := by
    have h := congrArg adjoint (hTP k)
    rw [adjoint_comp, ← star_eq_adjoint (P k), (hproj k).isSelfAdjoint.star_eq] at h
    exact h
  have hM k := norm_le_one_of_isometry (C.code k) (C.adjoint_comp_code k)
  have herr : Tendsto (fun k ↦ ‖(χ k).e ∘L T k - C.code k ∘L P k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (E k).error_le) ?_
    simpa only [mul_zero] using summable_tolerance.tendsto_atTop_zero.const_mul 2
  have hsum : Summable (fun k ↦ ‖(L k).op ∘L T k - T (k + 1) ∘L P k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (f := fun k ↦ 3 * tolerance k + 2 * tolerance (k + 1) +
        ‖(C.circuit k).op ∘L C.code k - C.code (k + 1)‖) ?_
      (((summable_tolerance.mul_left 3).add
        (((summable_nat_add_iff 1).2 summable_tolerance).mul_left 2)).add C.summable)
    intro k
    have hv := norm_le_one_of_isometry (C.circuit k).op (C.circuit k).adjoint_comp_op
    have hb := norm_comp_sub_comp_le_four (χ k).e (χ (k + 1)).e (χ (k + 1)).adjoint_comp
      (T k) (T (k + 1)) (C.code k) (C.code (k + 1)) (P k) (P (k + 1))
      (hproj k) (hT k) (hnest k) (L k).op (C.circuit k).op hv
    rw [norm_sub_rev (C.code (k + 1) ∘L P (k + 1))] at hb
    exact hb.trans (by linarith [hL k, (E k).error_le, (E (k + 1)).error_le])
  choose B hB0 hBa hBP hPB hBR hBheat hBtime using fun k ↦
    exists_band_generator X hX.nonneg hX.le_one (r k) (hr k).1 (hr k).2.1 (hr k).2.2
  let a k := -Real.log (r k)
  have ha k : 0 ≤ a k := neg_nonneg.mpr (Real.log_nonpos (hr k).1.le (hr k).2.1)
  let c (k : ℕ) := (2 + (C.n k : ℝ) * (d k : ℝ) + a k) ^ 2
  have hbase k : 1 ≤ 2 + (C.n k : ℝ) * (d k : ℝ) + a k := by
    linarith [ha k, mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.n k))
      (Nat.cast_nonneg (α := ℝ) (d k))]
  have hac k : a k ≤ c k := by
    dsimp [c]
    nlinarith [hbase k, ha k, mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.n k))
      (Nat.cast_nonneg (α := ℝ) (d k))]
  have hnc k : (C.n k : ℝ) ^ 2 ≤ c k := by
    have hd' : (1 : ℝ) ≤ d k := by exact_mod_cast hd k
    have hnd := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (C.n k)) hd'
    have hle : (C.n k : ℝ) ≤ 2 + (C.n k : ℝ) * (d k : ℝ) + a k := by linarith [ha k]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
  let K k := T k ∘L B k ∘L (T k)† + (c k : ℂ) • (1 - T k ∘L (T k)†)
  have hK k : 0 ≤ K k ∧ K k ≤ (c k : ℂ) • 1 :=
    spinEnergy_nonneg_and_le (T k) (P k) (hproj k) (hT k) (B k) (c k) (hB0 k)
      ((hBa k).trans (smul_le_smul_of_nonneg_right (by exact_mod_cast hac k) zero_le_one))
      ((ha k).trans (hac k))
  let F : FiniteSpinTower A R X := {
    n := C.n
    neZero := C.neZero
    n_succ := C.n_succ
    d := d
    d_pos := hd
    P := P
    isStarProjection := hproj
    P_succ_comp := hnest
    tendsto_P := hPlim
    P_vacuum := hPv
    T := T
    adjoint_comp_T := hT
    shift k := (E k).shift
    isBinShift k := (E k).isBinShift
    shift_comp_T k := (E k).shift_comp
    K := K
    c := c
    K_nonneg k := (hK k).1
    K_le k := (hK k).2
    shift_comp_K k := spinEnergy_commute (T k) (B k) (c k) (R (1 / C.n k)) (E k).shift
      (R (1 / C.n k)).property (binShift_mem_unitary (E k).isBinShift) (E k).shift_comp
      (hBR k _ (hX.rotation_comp _))
    exp_neg_K k t ht := by
      change exp (-(t : ℂ) • K k) = _
      rw [show K k = _ from rfl, spinEnergy_exp (T k) (P k) (hproj k) (hT k) (B k)
        (hBP k) (hPB k)]
      have hh := congrArg (fun M ↦ M ∘L (T k)†) (hBheat k t ht)
      change (exp (-(t : ℂ) • B k) ∘L P k) ∘L (T k)† =
        ((X ^ t) ∘L P k) ∘L (T k)† at hh
      simp only [comp_assoc, hPT k] at hh
      rw [hh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, neg_mul]
    exp_K_comp_T k t := by
      change exp (((t : ℂ) * Complex.I) • K k) ∘L T k = _
      rw [show K k = _ from rfl, spinEnergy_exp_comp (T k) (P k) (hproj k) (hT k) (B k)
        (hBP k) (hPB k)]
      let U := stripUnitary X t
      let z := (t : ℂ) * Complex.I
      have hPE : P k ∘L exp (z • B k) = exp (z • B k) ∘L P k := by
        apply Commute.exp_right (show Commute (P k) (z • B k) from ?_)
        change P k ∘L (z • B k) = (z • B k) ∘L P k
        rw [comp_smul, smul_comp, hPB k, hBP k]
      have hPU := comp_energyBand_comm X (r k) U (stripUnitary_comp_heat_comm X
        hX.nonneg hX.injective t)
      change T k ∘L exp (z • B k) = T k ∘L U
      calc
        T k ∘L exp (z • B k) = T k ∘L (exp (z • B k) ∘L P k) := by
          rw [← hPE, ← comp_assoc, hTP k]
        _ = T k ∘L (U ∘L P k) := by rw [hBtime k t]
        _ = T k ∘L U := by rw [hPU, ← comp_assoc, hTP k]
    tendsto_complement t ht :=
      tendsto_pow_mul_exp_neg_spinEnergy C.n d (tendsto_bins C) hd a ha t ht
    depth := C.depth
    width := C.width
    circuit := L
    summable := hsum
    lift I J h b k := (χ k).e† ∘L C.lift I J h b k ∘L (χ k).e
    eventually_isBinSupportedOn I J h b := by
      filter_upwards [C.eventually_isBinSupportedOn I J h b] with k hk
      obtain ⟨j, s, hs, hsn, hJ, hsupport⟩ := hk
      exact ⟨j, s, hs, hsn, hJ, isBinSupportedOn_chart_compression (C.basis k) (χ k).σ
        (χ k).e (χ k).apply_basis _ _ hsupport⟩
    norm_lift_le I J h b k :=
      (adjoint_compression_and_norm_le _ (χ k).adjoint_comp _).2.trans (C.norm_lift_le I J h b k)
    adjoint_lift I J h b k := by
      change ((χ k).e† ∘L C.lift I J h b k ∘L (χ k).e)† =
        (χ k).e† ∘L C.lift I J h (star b) k ∘L (χ k).e
      rw [(adjoint_compression_and_norm_le _ (χ k).adjoint_comp _).1, C.adjoint_lift]
    tendsto_lift I J h b ξ :=
      tendsto_norm_compression_comp_sub (fun k ↦ (χ k).e) (fun k ↦ (χ k).adjoint_comp)
        C.code hM P hPlim T herr b (C.lift I J h b) _ (C.norm_lift_le I J h b)
        (C.tendsto_lift I J h b) ξ
  }
  exact ⟨F, rfl, rfl, rfl, hRP, fun k ↦ comp_energyBand_comm X (r k) X rfl, hnc⟩

/-- The type of finite spin towers is inhabited when a cyclic vector code is given.
`module: finite-spin-tower-exists.nonempty` -/
theorem nonempty_finiteSpinTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X) (C : CyclicVectorCode A R) :
    Nonempty (FiniteSpinTower A R X) := by
  obtain ⟨F, _⟩ := exists_finiteSpinTower A R X hX C
  exact ⟨F⟩

end CftAnyons
