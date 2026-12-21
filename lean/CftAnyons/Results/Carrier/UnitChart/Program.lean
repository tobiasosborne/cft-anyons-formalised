/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparseClock
public import CftAnyons.Defs.SparsePrefixSpace
public import CftAnyons.Defs.BlockOperator

/-! # On-site matrices of the sparse clock program -/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CftAnyons.UnitChart

open Module ContinuousLinearMap InnerProductSpace

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

local notation "N" => n * R
local notation "Data" => Fin (n * R) → Option V
local notation "S" => EuclideanSpace ℂ Data
local notation "W" => Fin (n * R) → ClockLetter Unit (n * R)

open Classical in
private noncomputable def siteProgram (K : S →L[ℂ] S) (w : W) (t : Fin N) :
    Fibre n R V w →L[ℂ] Fibre n R V w :=
  if h : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn) then
    let read (x : ∀ l, Payload n R V (w l)) : Data :=
      fun l ↦ (x t).1 (Fin.cast h.1.symm l)
    let T := wordShift N (Option V) ^ (finRotate N t : ℕ)
    ((EuclideanSpace.basisFun _ _).toBasis.constr ℂ fun x ↦
      ∑ y, if ∀ l, l ≠ t → x l = y l then
        ⟪T (EuclideanSpace.single (read y) 1), K (T (EuclideanSpace.single (read x) 1))⟫_ℂ •
          EuclideanSpace.single y (1 : ℂ)
      else 0).toContinuousLinearMap
  else 0

set_option backward.isDefEq.respectTransparency false in
private theorem program_eq (δ : ℝ) (K : S →L[ℂ] S) (w : W) :
    program δ K w = (((1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) •
      ∑ t : Fin N, siteProgram K w t := by
  classical
  unfold program siteProgram
  dsimp only
  rw [Nat.cast_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split
  case h_1 q i hi hn h =>
    cases q
    have hh : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn) ↔ i + 1 = N := by
      simp only [h, payloadLength, and_iff_left_iff_imp]
      exact fun _ ↦ ⟨i, hi, hn, rfl⟩
    by_cases hN : i + 1 = N
    · rw [dite_eq_left hN, dite_eq_left (hh.mpr hN)]
    · rw [dite_eq_right hN, dite_eq_right (hh.not.mpr hN)]
  next a hx =>
    rw [dite_eq_right]
    simp_all

open Classical in
private noncomputable def headEmbedding (a : ClockLetter Unit N) (h : payloadLength a = N)
    (T : S ≃ₗᵢ[ℂ] S) :
    EuclideanSpace ℂ (Payload n R V a) →ₗᵢ[ℂ] S :=
  let b := EuclideanSpace.basisFun (Payload n R V a) ℂ
  let read (x : Payload n R V a) : Data := fun l ↦ x.1 (Fin.cast h.symm l)
  let f (x : Payload n R V a) := T (EuclideanSpace.single (read x) (1 : ℂ))
  let A := b.toBasis.constr ℂ f
  have hA : A ∘ b.toBasis = f := funext fun x ↦ Basis.constr_basis _ _ _ x
  have hinj : Function.Injective read := fun x y hxy ↦ Subtype.ext (funext fun l ↦
    congrFun hxy (Fin.cast h l))
  A.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    rw [hA]
    exact ((EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ hinj).comp_linearIsometry
      T.toLinearIsometry)

set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem headEmbedding_single (a : ClockLetter Unit N) (h : payloadLength a = N)
    (T : S ≃ₗᵢ[ℂ] S) (x : Payload n R V a) :
    headEmbedding a h T (EuclideanSpace.single x 1) =
      T (EuclideanSpace.single (fun l ↦ x.1 (Fin.cast h.symm l)) 1) := by
  rw [headEmbedding, LinearMap.coe_isometryOfOrthonormal, ← EuclideanSpace.basisFun_apply,
    ← OrthonormalBasis.coe_toBasis, Basis.constr_basis]

private theorem isSelfAdjoint_compress {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E →L[ℂ] H) {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (J.adjoint ∘L K ∘L J) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, hK.adjoint_eq]
  exact comp_assoc _ _ _

private theorem norm_compress_le {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E →ₗᵢ[ℂ] H) (K : H →L[ℂ] H) :
    ‖J.toContinuousLinearMap.adjoint ∘L K ∘L J.toContinuousLinearMap‖ ≤ ‖K‖ := by
  have hJ : ‖J.toContinuousLinearMap‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖J.toContinuousLinearMap.adjoint‖ * ‖K ∘L J.toContinuousLinearMap‖ :=
      opNorm_comp_le _ _
    _ ≤ 1 * (‖K‖ * 1) := by
      rw [adjoint.norm_map]
      gcongr
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
    _ = _ := by simp

open Classical in
private noncomputable def exteriorEquiv (w : W) (t : Fin N) :
    Fibre n R V w ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : ∀ i : {i : Fin N // i ≠ t}, Payload n R V (w i) ↦
        EuclideanSpace ℂ (Payload n R V (w t))) :=
  let e := (Equiv.piSplitAt t (fun i ↦ Payload n R V (w i))).trans
    ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (Pi.orthonormalBasis (fun _ ↦ EuclideanSpace.basisFun _ ℂ)).repr.symm

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem exteriorEquiv_single (w : W) (t : Fin N) (x : ∀ i, Payload n R V (w i)) :
    exteriorEquiv w t (EuclideanSpace.single x 1) =
      PiLp.single 2 (fun i : {i : Fin N // i ≠ t} ↦ x i) (EuclideanSpace.single (x t) 1) := by
  simp only [exteriorEquiv, LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single,
    OrthonormalBasis.repr_symm_single, Pi.orthonormalBasis_apply, EuclideanSpace.basisFun_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem siteProgram_eq (K : S →L[ℂ] S) (w : W) (t : Fin N)
    (h : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn)) :
    let T := wordShift N (Option V) ^ (finRotate N t : ℕ)
    let A := (headEmbedding (V := V) (w t) h.1 T).toContinuousLinearMap
    let B := (exteriorEquiv (V := V) w t).toLinearIsometry.toContinuousLinearMap
    siteProgram K w t = B.adjoint ∘L blockDiag (fun _ ↦ A.adjoint ∘L K ∘L A) ∘L B := by
  intro T A B
  apply ContinuousLinearMap.coe_injective
  let b := (EuclideanSpace.basisFun (∀ i, Payload n R V (w i)) ℂ).toBasis
  apply b.ext
  intro x
  apply ext_inner_left_basis b
  intro y
  have hb (z : ∀ i, Payload n R V (w i)) : b z = EuclideanSpace.single z 1 :=
    EuclideanSpace.basisFun_apply _ _ _
  rw [hb, hb]
  change ⟪EuclideanSpace.single y 1, siteProgram K w t (EuclideanSpace.single x 1)⟫_ℂ =
    ⟪EuclideanSpace.single y 1,
      (B.adjoint ∘L blockDiag (fun _ ↦ A.adjoint ∘L K ∘L A) ∘L B)
        (EuclideanSpace.single x 1)⟫_ℂ
  rw [siteProgram, dite_eq_left h, LinearMap.coe_toContinuousLinearMap',
    ← hb x, Basis.constr_basis, hb x, inner_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hB (z : ∀ i, Payload n R V (w i)) := exteriorEquiv_single w t z
  change _ = ⟪exteriorEquiv w t (EuclideanSpace.single y 1),
    blockDiag _ (exteriorEquiv w t (EuclideanSpace.single x 1))⟫_ℂ
  rw [hB, hB, PiLp.inner_single_left, blockDiag_apply, Finset.sum_eq_single y]
  · have hext : (fun i : {i : Fin N // i ≠ t} ↦ x i) = (fun i : {i : Fin N // i ≠ t} ↦ y i) ↔
        ∀ l, l ≠ t → x l = y l :=
      ⟨fun h l hl ↦ congrFun h ⟨l, hl⟩, fun h ↦ funext fun l ↦ h l l.2⟩
    by_cases hxy : ∀ l, l ≠ t → x l = y l
    · rw [ite_eq_left hxy, inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.single_eq_same, ← hext.mpr hxy, PiLp.single_eq_same]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        map_one, mul_one]
      change _ = ⟪headEmbedding _ h.1 T (EuclideanSpace.single (y t) 1),
        K (headEmbedding _ h.1 T (EuclideanSpace.single (x t) 1))⟫_ℂ
      rw [headEmbedding_single, headEmbedding_single]
    · rw [ite_eq_right hxy, inner_zero_right, PiLp.single_apply,
        ite_eq_right ((hext.not.mpr hxy) ∘ Eq.symm)]
      simp
  · intro z _ hzy
    split_ifs
    · simp [inner_smul_right, EuclideanSpace.inner_single_left, Ne.symm hzy]
    · simp
  · simp

private theorem siteProgram_bounds {K : S →L[ℂ] S} (hK : IsSelfAdjoint K) (w : W) (t : Fin N) :
    IsSelfAdjoint (siteProgram K w t) ∧ ‖siteProgram K w t‖ ≤ ‖K‖ := by
  classical
  by_cases h : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn)
  · rw [siteProgram_eq K w t h]
    refine ⟨isSelfAdjoint_compress _ (isSelfAdjoint_blockDiag fun _ ↦
      isSelfAdjoint_compress _ hK), ?_⟩
    exact (norm_compress_le _ _).trans (norm_blockDiag_le (norm_nonneg K)
      fun _ ↦ norm_compress_le _ _)
  · rw [siteProgram, dite_eq_right h]
    exact ⟨IsSelfAdjoint.zero _, by simp⟩

/-- The diagonal clock program is self-adjoint on every fibre and bounded by the sum of the
on-site bounds. `module: unit-chart.chart` -/
theorem program_bounds (δ : ℝ) (K : S →L[ℂ] S) (hK : IsSelfAdjoint K) :
    (∀ w : W, IsSelfAdjoint (program δ K w)) ∧
      ‖blockDiag (program δ K)‖ ≤
        N * ((1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2) / δ ^ 2) * ‖K‖ := by
  let γ := (1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2) / δ ^ 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  constructor
  · intro w
    rw [program_eq]
    change star ((γ : ℂ) • ∑ t : Fin N, siteProgram K w t) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
    simp only [γ, fun t ↦ (siteProgram_bounds hK w t).1.star_eq]
  · apply norm_blockDiag_le (by change 0 ≤ N * γ * ‖K‖; positivity)
    intro w
    rw [program_eq]
    change ‖(γ : ℂ) • ∑ t : Fin N, siteProgram K w t‖ ≤ N * γ * ‖K‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ, mul_comm (N : ℝ) γ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hγ
    calc
      _ ≤ ∑ _ : Fin N, ‖K‖ := Finset.sum_le_sum fun t _ ↦ (siteProgram_bounds hK w t).2
      _ = _ := by simp

/-- The program vanishes on a word with no full-length collecting head.
`module: unit-chart.chart` -/
theorem program_eq_zero (δ : ℝ) (K : S →L[ℂ] S) (w : W)
    (hw : ∀ t, ¬ (payloadLength (w t) = N ∧ ∃ i hi hn, w t = .G () i hi hn)) :
    program δ K w = 0 := by
  classical
  rw [program_eq]
  have h (t : Fin N) : siteProgram K w t = 0 := by rw [siteProgram, dite_eq_right (hw t)]
  simp only [h, Finset.sum_const_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- If the only occupied letter is a final head, its program is the compression of the data
operator by the shifted stored coordinates. `module: unit-chart.chart` -/
theorem program_final_head (δ : ℝ) (K : S →L[ℂ] S) (w : W) (t : Fin N)
    (ht : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn))
    (hzero : ∀ i, i ≠ t → payloadLength (w i) = 0)
    (B : Fibre n R V w →ₗᵢ[ℂ] S)
    (hB : ∀ x : ∀ i, Payload n R V (w i),
      B (EuclideanSpace.single x 1) =
        EuclideanSpace.single (fun l ↦ (x t).1 (Fin.cast ht.1.symm l)) 1)
    (x y : Fibre n R V w) :
    let T := wordShift N (Option V) ^ (finRotate N t : ℕ)
    let γ : ℝ := (1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2) / δ ^ 2
    ⟪y, program δ K w x⟫_ℂ = (γ : ℂ) * ⟪T (B y), K (T (B x))⟫_ℂ := by
  intro T γ
  have hn : N ≠ 0 := t.pos.ne'
  have hext (x y : ∀ i, Payload n R V (w i)) :
      ∀ i, i ≠ t → x i = y i := by
    intro i hi
    apply Subtype.ext
    funext l
    exact False.elim (Nat.not_lt_zero _ (l.isLt.trans_le (hzero i hi).le))
  let J := (T.toLinearIsometry.comp B).toContinuousLinearMap
  have hsite : siteProgram K w t = J.adjoint ∘L K ∘L J := by
    apply ContinuousLinearMap.coe_injective
    let b := (EuclideanSpace.basisFun (∀ i, Payload n R V (w i)) ℂ).toBasis
    apply b.ext
    intro a
    apply ext_inner_left_basis b
    intro b'
    have hb (z : ∀ i, Payload n R V (w i)) : b z = EuclideanSpace.single z 1 :=
      EuclideanSpace.basisFun_apply _ _ _
    rw [hb, hb]
    change ⟪EuclideanSpace.single b' 1, siteProgram K w t (EuclideanSpace.single a 1)⟫_ℂ =
      ⟪EuclideanSpace.single b' 1, (J.adjoint ∘L K ∘L J) (EuclideanSpace.single a 1)⟫_ℂ
    nth_rw 1 [← hb a]
    rw [siteProgram, dite_eq_left ht, LinearMap.coe_toContinuousLinearMap', Basis.constr_basis,
      inner_sum, Finset.sum_eq_single b']
    · rw [ite_eq_left (hext a b'), inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.single_eq_same]
      simp only [map_one, mul_one, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      change _ = ⟪T (B (EuclideanSpace.single b' 1)), K (T (B (EuclideanSpace.single a 1)))⟫_ℂ
      rw [hB, hB]
    · intro z _ hzb
      rw [ite_eq_left (hext a z), inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.single_eq_of_ne 2 (Ne.symm hzb)]
      simp
    · simp
  rw [program_eq, Finset.sum_eq_single t, hsite, smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  · rfl
  · intro j _ hj
    rw [siteProgram, dite_eq_right (fun h ↦ hn (h.1.symm.trans (hzero j hj)))]
  · simp

end CftAnyons.UnitChart
