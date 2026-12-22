/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.ForMathlib.IsometryExtensionExp
public import CftAnyons.Results.Carrier.SingleOffsetProgram
public import CftAnyons.Results.Carrier.SparseCode

/-!
# The single-offset program on the data space

The program operator `programOnData hR K = E₀ K E₀† + N (P - E₀ E₀†)` on the data space of
`N = n * R` sites is `J L J†`, where `J` is the inclusion of the sparse code `X` and `L` is the
single-offset program of `K` on `X`. The outputs of `single-offset-program` and `sparse-code` carry
over along `J`.

## Main results

* `CftAnyons.UnitChart.sparseInsert_isometry`: the insertions are isometries into the sparse code.
* `CftAnyons.UnitChart.programOnData_energy`: self-adjointness, support, norm and lower bounds.
* `CftAnyons.UnitChart.wordShift_pow_programOnData`: the shift by `R` sites.
* `CftAnyons.UnitChart.traceNorm_exp_programOnData_sub`: the heat on the sparse code.
-/

@[expose] public section

open ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons.UnitChart

/-- The data space of `n * R` sites. -/
local notation "𝔻" => fun n R d : ℕ ↦ EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))

section Abstract

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- If a unitary `T` restricts to a unitary `B` along `A`, then `A†` intertwines them. -/
private theorem adjoint_comp_eq_of_comp_eq {A : X →L[ℂ] F} {T : F →L[ℂ] F} {B : X →L[ℂ] X}
    (hT : T† ∘L T = 1) (hB : B ∘L B† = 1) (h : T ∘L A = A ∘L B) : A† ∘L T = B ∘L A† := by
  have h₁ : A ∘L B† = T† ∘L A := by
    calc A ∘L B† = (T† ∘L T) ∘L A ∘L B† := by rw [hT, one_def, id_comp]
      _ = T† ∘L (T ∘L A) ∘L B† := by simp only [comp_assoc]
      _ = T† ∘L A ∘L (B ∘L B†) := by rw [h]; simp only [comp_assoc]
      _ = T† ∘L A := by rw [hB, one_def, comp_id]
  have h₂ := congrArg adjoint h₁
  simpa only [adjoint_comp, adjoint_adjoint] using h₂.symm

/-- Conjugation by an isometry preserves the trace norm. -/
private theorem traceNorm_conj {J : X →L[ℂ] F} (hJ : J† ∘L J = 1) (A : X →L[ℂ] X) :
    traceNorm (J ∘L A ∘L J†) = traceNorm A := by
  have hleft (x : X) : (J†) (J x) = x := DFunLike.congr_fun hJ x
  have h : CFC.abs (J ∘L A ∘L J†) = J ∘L CFC.abs A ∘L J† := by
    refine CFC.sqrt_unique ?_ (nonneg_iff_isPositive.2
      ((nonneg_iff_isPositive.1 (CFC.abs_nonneg A)).conj_adjoint J))
    ext x
    have hA := DFunLike.congr_fun (CFC.abs_mul_abs A) ((J†) x)
    simp only [mul_apply_eq_comp, comp_apply, star_eq_adjoint, adjoint_comp, adjoint_adjoint,
      hleft] at hA ⊢
    rw [hA]
  rw [traceNorm, h, trace_comp_comp_adjoint hJ, traceNorm]

end Abstract

section Setup

variable {n R d : ℕ} [NeZero n]

private theorem finEquiv_finRotate_symm (i : Fin n) :
    ZMod.finEquiv n ((finRotate n).symm i) = ZMod.finEquiv n i - 1 := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [Equiv.symm_apply_apply, finRotate_apply, map_add, map_one, add_sub_cancel_right]

/-- The spin words relabelled by `Fin n`. -/
private noncomputable def relabel (n d : ℕ) [NeZero n] :
    SpinWords n d ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((ZMod.finEquiv n).symm.toEquiv.arrowCongr (Equiv.refl (Fin d)))

private theorem relabel_single (w : ZMod n → Fin d) :
    relabel n d (EuclideanSpace.single w 1) = EuclideanSpace.single (w ∘ ZMod.finEquiv n) 1 := by
  rw [relabel, LinearIsometryEquiv.piLpCongrLeft_single]
  rfl

private theorem spinWords_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A B : SpinWords n d →L[ℂ] G}
    (h : ∀ w, A (EuclideanSpace.single w 1) = B (EuclideanSpace.single w 1)) : A = B := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.ext fun w ↦ ?_)
  simpa using h w

/-- The insertions factor through isometries into the sparse code, on which the word shift acts. -/
private theorem exists_insertion (n R d : ℕ) [NeZero n] :
    ∃ (V : Fin R → SpinWords n d →ₗᵢ[ℂ] sparsePrefixSpace n R (Fin d) (n * R))
      (T : sparsePrefixSpace n R (Fin d) (n * R) ≃ₗᵢ[ℂ] sparsePrefixSpace n R (Fin d) (n * R)),
      (∀ s, sparseInsert n R d s =
        (sparsePrefixSpace n R (Fin d) (n * R)).subtypeL ∘L (V s).toContinuousLinearMap) ∧
      (∀ v, (T v : 𝔻 n R d) = wordShift (n * R) (Option (Fin d)) v) ∧
      ∀ (s : Fin R) x, T (V s x) = if h : (s : ℕ) + 1 < R then V ⟨s + 1, h⟩ x else
        V ⟨0, s.pos⟩ ((relabel n d).symm (wordShift n (Fin d) (relabel n d x))) := by
  obtain ⟨E, T, hE, hT, -, -, hTE⟩ := exists_sparseEmbedding n R (Fin d) (NeZero.one_le (n := n))
  refine ⟨fun s ↦ (E s).comp (relabel n d).toLinearIsometry, T, fun s ↦ spinWords_ext fun w ↦ ?_,
    hT, fun s x ↦ ?_⟩
  · rw [sparseInsert_single, ← hE]
    simp [relabel_single]
  · simpa using hTE s (relabel n d x)

private theorem shift_eq {S : SpinWords n d →L[ℂ] SpinWords n d}
    (hS : IsBinShift (spinWordBasis n d) S) (x : SpinWords n d) :
    (relabel n d).symm (wordShift n (Fin d) (relabel n d x)) = S x := by
  let S' := (((relabel n d).trans (wordShift n (Fin d))).trans (relabel n d).symm)
  suffices h : (S'.toContinuousLinearEquiv : SpinWords n d →L[ℂ] SpinWords n d) = S from
    DFunLike.congr_fun h x
  refine spinWords_ext fun w ↦ ?_
  have hw : S (EuclideanSpace.single w 1) = EuclideanSpace.single (fun i ↦ w (i - 1)) 1 := by
    simpa using hS w
  rw [hw]
  change (relabel n d).symm (wordShift n (Fin d) (relabel n d (EuclideanSpace.single w 1))) = _
  rw [LinearIsometryEquiv.symm_apply_eq, relabel_single, relabel_single, wordShift_single]
  congr 1
  exact funext fun i ↦ congrArg w (finEquiv_finRotate_symm i)

omit [NeZero n] in
private theorem subtypeL_adjoint_comp (X : Submodule ℂ (𝔻 n R d)) [CompleteSpace X] :
    X.subtypeL† ∘L X.subtypeL = 1 :=
  X.subtypeₗᵢ.adjoint_comp_self

/-- The program operator is the single-offset program on the sparse code, extended by zero. -/
private theorem programOnData_eq (hR : 0 < R) (K : SpinWords n d →L[ℂ] SpinWords n d)
    {V : SpinWords n d →L[ℂ] sparsePrefixSpace n R (Fin d) (n * R)}
    (hV : sparseInsert n R d ⟨0, hR⟩ = (sparsePrefixSpace n R (Fin d) (n * R)).subtypeL ∘L V) :
    programOnData hR K = (sparsePrefixSpace n R (Fin d) (n * R)).subtypeL ∘L
      (V ∘L K ∘L V† + ((n * R : ℕ) : ℝ) • (1 - V ∘L V†)) ∘L
        (sparsePrefixSpace n R (Fin d) (n * R)).subtypeL† := by
  rw [programOnData, hV, ← Submodule.adjoint_subtypeL, adjoint_comp]
  ext1 x
  simp only [add_apply, comp_apply, smul_apply, sub_apply, one_apply_eq_self, map_add, map_sub,
    map_smul_of_tower]

end Setup

/-- The insertion of the spin words at the offset `s` is an isometry with range in the sparse code.
`module: sparse-program.isometry` -/
theorem sparseInsert_isometry {n R d : ℕ} [NeZero n] (s : Fin R) :
    adjoint (sparseInsert n R d s) ∘L sparseInsert n R d s = 1 ∧
      ∀ x, sparseInsert n R d s x ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
  obtain ⟨V, -, hV, -⟩ := exists_insertion n R d
  rw [hV s]
  refine ⟨?_, fun x ↦ (V s x).2⟩
  rw [adjoint_comp, comp_assoc, ← comp_assoc _ _ (V s).toContinuousLinearMap,
    subtypeL_adjoint_comp, one_def, id_comp]
  exact (V s).adjoint_comp_self

/-- The program operator of a self-adjoint `K` is self-adjoint, lives on the sparse code, extends
`K` along the insertion at the offset `0`, and has the norm bound `N` and the nonpositive lower
bounds of `K`. `module: sparse-program.energy` -/
theorem programOnData_energy {n R d : ℕ} [NeZero n] (hR : 0 < R)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) :
    let X := sparsePrefixSpace n R (Fin d) (n * R)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    let P := X.subtypeL ∘L X.orthogonalProjectionOnto
    let Q := programOnData hR K
    let E := sparseInsert n R d ⟨0, hR⟩
    IsSelfAdjoint Q ∧ P ∘L Q = Q ∧ Q ∘L P = Q ∧ Q ∘L E = E ∘L K ∧
      (‖K‖ ≤ (n * R : ℕ) → ‖Q‖ ≤ (n * R : ℕ)) ∧ ∀ c : ℝ, 0 ≤ c → -c • 1 ≤ K → -c • 1 ≤ Q := by
  intro X P Q E
  obtain ⟨V, -, hV, -⟩ := exists_insertion n R d
  set V₀ := (V ⟨0, hR⟩).toContinuousLinearMap
  have hVV : V₀† ∘L V₀ = 1 := (V ⟨0, hR⟩).adjoint_comp_self
  set J := X.subtypeL
  have hJ : J† ∘L J = 1 := subtypeL_adjoint_comp X
  have hJl (x : X) : (J†) (J x) = x := DFunLike.congr_fun hJ x
  have hVl (x : SpinWords n d) : (V₀†) (V₀ x) = x := DFunLike.congr_fun hVV x
  have hE : E = J ∘L V₀ := hV _
  have hP : P = J ∘L J† := by rw [Submodule.adjoint_subtypeL]
  set L := V₀ ∘L K ∘L V₀† + ((n * R : ℕ) : ℝ) • (1 - V₀ ∘L V₀†) with hL
  have hQ : Q = J ∘L L ∘L J† := programOnData_eq hR K hE
  obtain ⟨hLsa, -, -, hLn, hLc⟩ := singleOffset_energy (1 : SpinWords n d ≃ₗᵢ[ℂ] SpinWords n d)
    (1 : X ≃ₗᵢ[ℂ] X) R (V ⟨0, hR⟩) (fun x ↦ by simp) K hK (fun x ↦ rfl) ((n * R : ℕ) : ℝ)
  have hN : (0 : ℝ) ≤ (n * R : ℕ) := Nat.cast_nonneg _
  refine ⟨hQ ▸ hLsa.conj_adjoint J, ?_, ?_, ?_, fun hKn ↦ ?_, fun c hc hKc ↦ ?_⟩
  · ext1 x
    simp only [hP, hQ, comp_apply, hJl]
  · ext1 x
    simp only [hP, hQ, comp_apply, hJl]
  · ext1 x
    simp only [hQ, hE, hL, comp_apply, add_apply, smul_apply, sub_apply, one_apply_eq_self, hJl,
      hVl, sub_self, smul_zero, add_zero]
  · have hJn : ‖J‖ ≤ 1 := X.subtypeₗᵢ.norm_toContinuousLinearMap_le
    calc ‖Q‖ ≤ ‖J‖ * (‖L‖ * ‖J†‖) := by
          rw [hQ]
          exact (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (‖L‖ * 1) := by
          gcongr
          rwa [LinearIsometryEquiv.norm_map]
      _ = ‖L‖ := by ring
      _ ≤ (n * R : ℕ) := hLn.trans (max_le hKn (abs_of_nonneg hN).le)
  · have h : Q - -c • 1 = J ∘L (L - -c • 1) ∘L J† + (c : ℂ) • (1 - J ∘L J†) := by
      ext1 x
      simp only [hQ, sub_apply, add_apply, comp_apply, smul_apply, one_apply_eq_self, map_sub,
        map_smul_of_tower, Complex.coe_smul]
      module
    rw [← sub_nonneg, h, nonneg_iff_isPositive]
    refine ((nonneg_iff_isPositive.1 (sub_nonneg.2 (hLc c hKc (by linarith)))).conj_adjoint J).add
      ((isPositive_one_sub_comp_adjoint hJ).smul_of_nonneg (by exact_mod_cast hc))

/-- The word shift by `R` sites acts on the inserted spin words as the shift of the bins, and it
commutes with the program operator of a shift-invariant `K`. `module: sparse-program.shift` -/
theorem wordShift_pow_programOnData {n R d : ℕ} [NeZero n] (hR : 0 < R)
    {K S : SpinWords n d →L[ℂ] SpinWords n d}
    (hS : IsBinShift (spinWordBasis n d) S) (hKS : Commute K S) :
    let T := wordShift (n * R) (Option (Fin d))
    let E := sparseInsert n R d ⟨0, hR⟩
    (∀ x, (T ^ R) (E x) = E (S x)) ∧
      ∀ v, (T ^ R) (programOnData hR K v) = programOnData hR K ((T ^ R) v) := by
  intro T E
  let X := sparsePrefixSpace n R (Fin d) (n * R)
  obtain ⟨V, TX, hV, hTX, hVT⟩ : ∃ (V : Fin R → SpinWords n d →ₗᵢ[ℂ] X) (TX : X ≃ₗᵢ[ℂ] X), _ :=
    exists_insertion n R d
  let S' := (((relabel n d).trans (wordShift n (Fin d))).trans (relabel n d).symm)
  have hpow (k : ℕ) (v : X) : ((TX ^ k) v : 𝔻 n R d) = (T ^ k) v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, Function.comp_apply, hTX, ih]
  have hTE (x : SpinWords n d) : (T ^ R) (E x) = E (S x) := by
    have h := sparseOffset_pow hR S' V TX hVT x
    have h' := congrArg (Subtype.val : X → 𝔻 n R d) h
    rw [hpow, show S' x = S x from shift_eq hS x] at h'
    change (T ^ R) (sparseInsert n R d _ x) = sparseInsert n R d _ (S x)
    rw [hV]
    exact h'
  refine ⟨hTE, fun v ↦ ?_⟩
  let W : 𝔻 n R d →L[ℂ] 𝔻 n R d := (T ^ R).toLinearIsometry.toContinuousLinearMap
  let B : X →L[ℂ] X := (TX ^ R).toContinuousLinearEquiv
  have hW : W† ∘L W = 1 := (T ^ R).toLinearIsometry.adjoint_comp_self
  have hB : B ∘L B† = 1 := by
    rw [show B† = _ from (TX ^ R).adjoint_eq_symm]
    exact ContinuousLinearMap.ext fun x ↦ (TX ^ R).apply_symm_apply x
  have hEW : E† ∘L W = S ∘L E† :=
    adjoint_comp_eq_of_comp_eq hW hS.comp_adjoint (ContinuousLinearMap.ext hTE)
  have hJW : X.orthogonalProjectionOnto ∘L W = B ∘L X.orthogonalProjectionOnto := by
    have h : W ∘L X.subtypeL = X.subtypeL ∘L B :=
      ContinuousLinearMap.ext fun x ↦ (hpow R x).symm
    simpa only [Submodule.adjoint_subtypeL] using adjoint_comp_eq_of_comp_eq hW hB h
  have hEv : (E†) ((T ^ R) v) = S ((E†) v) := DFunLike.congr_fun hEW v
  have hJv : (X.orthogonalProjectionOnto ((T ^ R) v) : 𝔻 n R d) =
      (T ^ R) (X.orthogonalProjectionOnto v : 𝔻 n R d) := by
    have h := congrArg (Subtype.val : X → 𝔻 n R d) (DFunLike.congr_fun hJW v)
    exact h.trans (hpow R _)
  have hKv (x : SpinWords n d) : K (S x) = S (K x) := DFunLike.congr_fun hKS.eq x
  change (T ^ R) (E (K ((E†) v)) + ((n * R : ℕ) : ℝ) •
      ((X.orthogonalProjectionOnto v : 𝔻 n R d) - E ((E†) v))) =
    E (K ((E†) ((T ^ R) v))) + ((n * R : ℕ) : ℝ) •
      ((X.orthogonalProjectionOnto ((T ^ R) v) : 𝔻 n R d) - E ((E†) ((T ^ R) v)))
  rw [hEv, hJv, hKv, map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_sub, hTE, hTE]

/-- The heat of the program operator on the sparse code differs from the inserted heat of `K` by the
heat of the energy `N` on the remaining `(R - 1) * d ^ n` dimensions of the code.
`module: sparse-program.heat` -/
theorem traceNorm_exp_programOnData_sub {n R d : ℕ} [NeZero n] (hR : 0 < R)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) (t : ℝ) :
    let X := sparsePrefixSpace n R (Fin d) (n * R)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    let P := X.subtypeL ∘L X.orthogonalProjectionOnto
    let Q := programOnData hR K
    let E := sparseInsert n R d ⟨0, hR⟩
    traceNorm (P ∘L NormedSpace.exp (-t • Q) - E ∘L NormedSpace.exp (-t • K) ∘L adjoint E) =
        ((R : ℝ) - 1) * d ^ n * Real.exp (-t * (n * R : ℕ)) ∧
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)))
          (P ∘L NormedSpace.exp (-t • Q) : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) →L[ℂ]
            EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)))).re =
        (LinearMap.trace ℂ (SpinWords n d)
          (NormedSpace.exp (-t • K) : SpinWords n d →L[ℂ] SpinWords n d)).re +
          ((R : ℝ) - 1) * d ^ n * Real.exp (-t * (n * R : ℕ)) := by
  intro X P Q E
  obtain ⟨V, -, hV, -⟩ := exists_insertion n R d
  set V₀ := (V ⟨0, hR⟩).toContinuousLinearMap
  set J := X.subtypeL
  have hJ : J† ∘L J = 1 := subtypeL_adjoint_comp X
  have hJl (x : X) : (J†) (J x) = x := DFunLike.congr_fun hJ x
  have hE : E = J ∘L V₀ := hV _
  have hP : P = J ∘L J† := by rw [Submodule.adjoint_subtypeL]
  set L := V₀ ∘L K ∘L V₀† + ((n * R : ℕ) : ℝ) • (1 - V₀ ∘L V₀†)
  have hQ : Q = J ∘L L ∘L J† := programOnData_eq hR K hE
  have hexp : P ∘L NormedSpace.exp (-t • Q) = J ∘L NormedSpace.exp (-t • L) ∘L J† := by
    have hc : J† ∘L (-t • Q) ∘L J = -t • L := by
      ext1 x
      simp only [hQ, comp_apply, smul_apply, map_smul_of_tower, hJl]
    have h := adjoint_comp_exp_of_eq_comp_comp_adjoint hJ (-t • Q) (by
      rw [hc, hQ, smul_comp, comp_smul])
    rw [hP, comp_assoc, h, hc]
  have hsub : P ∘L NormedSpace.exp (-t • Q) - E ∘L NormedSpace.exp (-t • K) ∘L E† =
      J ∘L (NormedSpace.exp (-t • L) - V₀ ∘L NormedSpace.exp (-t • K) ∘L V₀†) ∘L J† := by
    rw [hexp, hE, adjoint_comp]
    ext1 x
    simp only [sub_apply, comp_apply, map_sub]
  have hdim : (finrank ℂ X : ℝ) - finrank ℂ (SpinWords n d) = ((R : ℝ) - 1) * d ^ n := by
    rw [(sparsePrefixSpace_spec n R (Fin d) NeZero.one_le).2.2.2]
    simp only [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  obtain ⟨h₁, h₂⟩ := singleOffset_heat (V ⟨0, hR⟩) K hK ((n * R : ℕ) : ℝ) t
  rw [hdim] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [hsub, traceNorm_conj hJ]
    exact h₁
  · rw [hexp, trace_comp_comp_adjoint hJ]
    exact h₂

/-- One bin with one letter and two sites, and `K = 1`: the heat of the program on the sparse code
has the trace `e^{-t} + e^{-2t}`. -/
example (t : ℝ) :
    let X := sparsePrefixSpace 1 2 (Fin 1) (1 * 2)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (1 * 2) → Option (Fin 1)))
      ((X.subtypeL ∘L X.orthogonalProjectionOnto) ∘L
        NormedSpace.exp (-t • programOnData two_pos (1 : SpinWords 1 1 →L[ℂ] SpinWords 1 1)) :
        EuclideanSpace ℂ (Fin (1 * 2) → Option (Fin 1)) →L[ℂ] _)).re =
      Real.exp (-t) + Real.exp (-t * 2) := by
  intro X
  have h := (traceNorm_exp_programOnData_sub (n := 1) (d := 1) two_pos (IsSelfAdjoint.one _) t).2
  have h₁ : NormedSpace.exp (-t • (1 : SpinWords 1 1 →L[ℂ] SpinWords 1 1)) =
      (Real.exp (-t) : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ, Complex.coe_smul]
  refine h.trans ?_
  rw [h₁, toLinearMap_smul, map_smul, toLinearMap_one, LinearMap.trace_one]
  norm_num [finrank_euclideanSpace, ZMod.card, Complex.exp_ofReal_re, ← Complex.ofReal_neg]

end CftAnyons.UnitChart
