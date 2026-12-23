/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
public import CftAnyons.Defs.VonNeumannTensor
import CftAnyons.Defs.TypeIFactor
import CftAnyons.Results.Fermion.EvenExpectations
import CftAnyons.Results.Nets.TensorCommutation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Conditional expectations of tensor products

Isometries in the smaller algebra with orthogonal ranges that sum to one turn the expectation of `M`
into one of `M ⊗ B(K)`, which restricts to `M ⊗ P`. No slice maps are used.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open ContinuousLinearMap
open HilbertTensor (tmul)

/-! ### Membership in a tensor product -/

private theorem map_mem {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {a : H →L[ℂ] H}
    {b : K →L[ℂ] K} (ha : a ∈ A) (hb : b ∈ B) : HilbertTensor.map a b ∈ vonNeumannTensor A B := by
  have h := mul_mem (map_one_right_mem_vonNeumannTensor B ha)
    (map_one_left_mem_vonNeumannTensor A hb)
  rwa [HilbertTensor.map_mul_map, mul_one, one_mul] at h

omit [CompleteSpace H] [CompleteSpace K] in
private theorem commute_map (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    Commute (HilbertTensor.map a 1) (HilbertTensor.map 1 b) := by
  rw [Commute, SemiconjBy, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map]
  simp only [mul_one, one_mul]

private theorem commute_map_of_mem {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K}
    {c : H →L[ℂ] H} (hc : c ∈ A.commutant) {X : H ⊗̂ K →L[ℂ] H ⊗̂ K}
    (hX : X ∈ vonNeumannTensor A B) : Commute (HilbertTensor.map c 1) X := by
  refine mem_vonNeumannTensor_iff.mp hX _ (fun a ha ↦ ?_) fun b _ ↦ (commute_map c b).symm
  rw [Commute, SemiconjBy, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map,
    VonNeumannAlgebra.mem_commutant_iff.mp hc a ha]

private theorem commute_map_of_mem' {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K}
    {d : K →L[ℂ] K} (hd : d ∈ B.commutant) {X : H ⊗̂ K →L[ℂ] H ⊗̂ K}
    (hX : X ∈ vonNeumannTensor A B) : Commute (HilbertTensor.map 1 d) X := by
  refine mem_vonNeumannTensor_iff.mp hX _ (fun a _ ↦ commute_map a d) fun b hb ↦ ?_
  rw [Commute, SemiconjBy, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map,
    VonNeumannAlgebra.mem_commutant_iff.mp hd b hb]

private theorem vonNeumannTensor_mono {A₀ A : VonNeumannAlgebra H} {B₀ B : VonNeumannAlgebra K}
    (hA : A₀ ≤ A) (hB : B₀ ≤ B) : vonNeumannTensor A₀ B₀ ≤ vonNeumannTensor A B :=
  fun _ hX ↦ mem_vonNeumannTensor_iff.mpr fun C h h' ↦
    mem_vonNeumannTensor_iff.mp hX C (fun a ha ↦ h a (hA ha)) fun b hb ↦ h' b (hB hb)

/-- An operator that commutes with `A' ⊗ 1` and `1 ⊗ B'` lies in the tensor product. -/
private theorem mem_of_commute_commutant {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K}
    {T : H ⊗̂ K →L[ℂ] H ⊗̂ K} (hA : ∀ c ∈ A.commutant, Commute (HilbertTensor.map c 1) T)
    (hB : ∀ d ∈ B.commutant, Commute (HilbertTensor.map 1 d) T) : T ∈ vonNeumannTensor A B := by
  have h := commutant_vonNeumannTensor A.commutant B.commutant
  rw [VonNeumannAlgebra.commutant_commutant, VonNeumannAlgebra.commutant_commutant] at h
  rw [← h, VonNeumannAlgebra.mem_commutant_iff]
  exact fun g hg ↦ (mem_vonNeumannTensor_iff.mp hg T hA hB).symm.eq

/-! ### Transport along a unitary -/

/-- A normal conditional expectation, transported along a unitary, with its lower bounds. -/
private theorem IsNormalExpectation.transport {L L₁ : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [CompleteSpace L₁] (V : L ≃ₗᵢ[ℂ] L₁) {Q R : VonNeumannAlgebra L} {Q₁ R₁ : VonNeumannAlgebra L₁}
    {F : (L₁ →L[ℂ] L₁) → (L₁ →L[ℂ] L₁)} (hF : IsNormalExpectation Q₁ R₁ F) (hQR : Q ≤ R)
    (hR : ∀ X ∈ R, V.conjStarAlgEquiv X ∈ R₁) (hQ : ∀ X ∈ Q, V.conjStarAlgEquiv X ∈ Q₁)
    (hG : ∀ X ∈ R, V.conjStarAlgEquiv.symm (F (V.conjStarAlgEquiv X)) ∈ Q) :
    IsNormalExpectation Q R (fun X ↦ V.conjStarAlgEquiv.symm (F (V.conjStarAlgEquiv X))) ∧
      ∀ c : ℝ, (∀ z ∈ R₁, 0 ≤ z → c • z ≤ F z) →
        ∀ X ∈ R, 0 ≤ X → c • X ≤ V.conjStarAlgEquiv.symm (F (V.conjStarAlgEquiv X)) := by
  refine ⟨⟨hQR, hG, fun X hX Y hY ↦ ?_, fun z X hX ↦ ?_, fun X hX ↦ ?_, fun X hX hX₀ ↦ ?_,
    fun X hX ↦ ?_, fun Y hY X hX Z hZ ↦ ?_, ?_⟩, fun c hc X hX hX₀ ↦ ?_⟩
  · rw [_root_.map_add V.conjStarAlgEquiv, hF.map_add _ (hR X hX) _ (hR Y hY),
      _root_.map_add V.conjStarAlgEquiv.symm]
  · rw [_root_.map_smul V.conjStarAlgEquiv, hF.map_smul z _ (hR X hX),
      _root_.map_smul V.conjStarAlgEquiv.symm]
  · rw [StarHomClass.map_star V.conjStarAlgEquiv, hF.map_star _ (hR X hX),
      StarHomClass.map_star V.conjStarAlgEquiv.symm]
  · exact map_nonneg _ (hF.nonneg _ (hR X hX) (map_nonneg _ hX₀))
  · rw [hF.of_mem _ (hQ X hX), StarAlgEquiv.symm_apply_apply]
  · rw [map_mul, map_mul, hF.bimodule _ (hQ Y hY) _ (hR X hX) _ (hQ Z hZ), map_mul, map_mul,
      StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  · have h : IsNormalOn (R : Set (L →L[ℂ] L)) fun X ↦ V.conjStarAlgEquiv X :=
      (IsNormalOn.id _).comp_clm (V : L →L[ℂ] L₁) (V.symm : L₁ →L[ℂ] L)
    exact (hF.normal.comp h fun r ↦ ⟨r, fun X hX hr ↦ ⟨hR X hX,
      (NonUnitalStarAlgHom.norm_apply_le V.conjStarAlgEquiv X).trans hr⟩⟩).comp_clm
        (V.symm : L₁ →L[ℂ] L) (V : L →L[ℂ] L₁)
  · have h := OrderHomClass.mono V.conjStarAlgEquiv.symm (hc _ (hR X hX) (map_nonneg _ hX₀))
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ), _root_.map_smul V.conjStarAlgEquiv.symm,
      StarAlgEquiv.symm_apply_apply, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] at h

/-! ### The unitary of a family of isometries -/

section unitary

variable {κ : Type*} (e : HilbertBasis κ ℂ K) {s : κ → H →L[ℂ] H}

private theorem inner_apply_apply (hs₁ : ∀ k, star (s k) * s k = 1) (k : κ) (x y : H) :
    inner ℂ (s k x) (s k y) = inner ℂ x y := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, hs₁, one_apply_eq_self]

omit [CompleteSpace K] in
/-- The vectors `x ⊗ e k` are a Hilbert sum of copies of `H`. -/
private theorem isHilbertSum_tmul : ∃ j : κ → H →ₗᵢ[ℂ] H ⊗̂ K,
    (∀ k x, j k x = tmul x (e k)) ∧ IsHilbertSum ℂ (fun _ : κ ↦ H) j := by
  let j (k : κ) : H →ₗᵢ[ℂ] H ⊗̂ K :=
    { toLinearMap := (tmul.flip (e k)).toLinearMap
      norm_map' := fun x ↦ (HilbertTensor.norm_tmul x (e k)).trans (by
        rw [e.orthonormal.1 k, mul_one]) }
  have hj (k : κ) (x : H) : j k x = tmul x (e k) := rfl
  refine ⟨j, hj, .mk (fun k l hkl x y ↦ ?_) ?_⟩
  · rw [hj, hj, HilbertTensor.inner_tmul, e.orthonormal.2 hkl, mul_zero]
  · have hD := (⨆ k, LinearMap.range (j k).toLinearMap).isClosed_topologicalClosure
    refine fun z _ ↦ closure_minimal (Submodule.span_le.mpr ?_) hD
      (HilbertTensor.dense_span_tmul z)
    rintro _ ⟨x, y, rfl⟩
    refine mem_closure_of_tendsto ((e.hasSum_repr y).mapL (tmul x)) (.of_forall fun t ↦ ?_)
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k ⟨x, rfl⟩)

/-- Isometries with orthogonal ranges that sum to one make `H` a Hilbert sum of copies of `H`. -/
private theorem isHilbertSum_isometries (hs : Pairwise fun k l ↦ star (s k) * s l = 0)
    (hs₁ : ∀ k, star (s k) * s k = 1) (hsum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ) :
    ∃ j : κ → H →ₗᵢ[ℂ] H, (∀ k x, j k x = s k x) ∧ IsHilbertSum ℂ (fun _ : κ ↦ H) j := by
  let j (k : κ) : H →ₗᵢ[ℂ] H := (s k).toLinearMap.isometryOfInner (inner_apply_apply hs₁ k)
  have hj (k : κ) (x : H) : j k x = s k x := rfl
  refine ⟨j, hj, .mk (fun k l hkl x y ↦ ?_) fun z _ ↦ ?_⟩
  · rw [hj, hj, ← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, hs hkl, zero_apply,
      inner_zero_right]
  · exact mem_closure_of_tendsto (hsum z) (.of_forall fun t ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.mem_iSup_of_mem k ⟨star (s k) z, rfl⟩)

omit [CompleteSpace K] in
/-- The unitary `W : H ⊗̂ K → H` with `W (x ⊗ e k) = s k x`. -/
private theorem exists_unitary (hs : Pairwise fun k l ↦ star (s k) * s l = 0)
    (hs₁ : ∀ k, star (s k) * s k = 1) (hsum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ) :
    ∃ W : H ⊗̂ K ≃ₗᵢ[ℂ] H, ∀ k x, W (tmul x (e k)) = s k x := by
  classical
  obtain ⟨i, hi, hi'⟩ := isHilbertSum_tmul (H := H) e
  obtain ⟨j, hj, hj'⟩ := isHilbertSum_isometries hs hs₁ hsum
  refine ⟨hi'.linearIsometryEquiv.trans hj'.linearIsometryEquiv.symm, fun k x ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, ← hi, ← hi'.linearIsometryEquiv_symm_apply_single x,
    LinearIsometryEquiv.apply_symm_apply, hj'.linearIsometryEquiv_symm_apply_single, hj]

variable {e} {W : H ⊗̂ K ≃ₗᵢ[ℂ] H} (hW : ∀ k x, W (tmul x (e k)) = s k x)
include hW

omit [CompleteSpace K] in
/-- Conjugation by `W` takes `C ⊗ 1` to `C` if `C` commutes with the isometries. -/
private theorem conj_map_one {R : VonNeumannAlgebra H} (hsR : ∀ k, s k ∈ R) {C : H →L[ℂ] H}
    (hC : C ∈ R.commutant) : W.conjStarAlgEquiv (HilbertTensor.map C 1) = C := by
  have h : (W : H ⊗̂ K →L[ℂ] H) ∘L HilbertTensor.map C 1 = C ∘L (W : H ⊗̂ K →L[ℂ] H) := by
    refine HilbertTensor.ext_tmul fun x ↦ DFunLike.congr_fun (f :=
      ((W : H ⊗̂ K →L[ℂ] H) ∘L HilbertTensor.map C 1) ∘L tmul x)
      (g := (C ∘L (W : H ⊗̂ K →L[ℂ] H)) ∘L tmul x) (ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span) ?_)
    rintro _ ⟨k, rfl⟩
    change W (HilbertTensor.map C 1 (tmul x (e k))) = C (W (tmul x (e k)))
    rw [HilbertTensor.map_tmul, one_apply_eq_self, hW, hW]
    exact (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hC _ (hsR k)) x)
  ext y
  have := DFunLike.congr_fun h (W.symm y)
  simpa using this

/-- Conjugation by `W` maps `R ⊗ B` into `R` if the isometries lie in `R`. -/
private theorem conj_mem {R : VonNeumannAlgebra H} (hsR : ∀ k, s k ∈ R) {B : VonNeumannAlgebra K}
    {X : H ⊗̂ K →L[ℂ] H ⊗̂ K} (hX : X ∈ vonNeumannTensor R B) : W.conjStarAlgEquiv X ∈ R := by
  rw [← R.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro C hC
  have h := (commute_map_of_mem hC hX).map W.conjStarAlgEquiv
  rwa [conj_map_one hW hsR hC] at h

omit [CompleteSpace K] in
/-- The matrix entries of the conjugate of `a ⊗ b`. -/
private theorem star_mul_conj_map_mul (a : H →L[ℂ] H) (b : K →L[ℂ] K) (k l : κ) :
    star (s k) * W.conjStarAlgEquiv (HilbertTensor.map a b) * s l =
      (inner ℂ (e k) (b (e l)) : ℂ) • a := by
  ext x
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← hW l, W.symm_apply_apply, ← hW k,
    W.inner_map_map, HilbertTensor.map_tmul, HilbertTensor.inner_tmul, smul_apply, inner_smul_right,
    mul_comm]

end unitary

/-- An operator is determined by its matrix entries. -/
private theorem eq_of_entries {κ : Type*} {s : κ → H →L[ℂ] H}
    (hsum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ) {A B : H →L[ℂ] H}
    (h : ∀ k l, star (s k) * A * s l = star (s k) * B * s l) : A = B := by
  have key {A B : H →L[ℂ] H} (h : ∀ k, star (s k) * A = star (s k) * B) : A = B := by
    ext x
    refine (hsum (A x)).unique ?_
    convert hsum (B x) using 3 with k
    exact DFunLike.congr_fun (h k) x
  refine star_injective (key fun l ↦ ?_)
  have hl : A * s l = B * s l := key fun k ↦ by rw [← mul_assoc, ← mul_assoc, h k l]
  rw [← star_mul, ← star_mul, hl]

/-! ### The three expectations -/

/-- Let `E` be a normal conditional expectation of `M` onto `N`, and let `N` contain isometries with
orthogonal ranges that sum to `1`, indexed by a Hilbert basis of `K`. Then `E ⊗ id` is a normal
conditional expectation of `M ⊗ P` onto `N ⊗ P` for every von Neumann algebra `P` on `K`, and every
Pimsner-Popa constant of `E` is one of `E ⊗ id`. `module: tensor-expectation.right` -/
theorem IsNormalExpectation.exists_tensor_right {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {κ : Type*}
    (e : HilbertBasis κ ℂ K) (s : κ → H →L[ℂ] H) (hsN : ∀ k, s k ∈ N)
    (hs : Pairwise fun k l ↦ star (s k) * s l = 0) (hs₁ : ∀ k, star (s k) * s k = 1)
    (hsum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ) (P : VonNeumannAlgebra K) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor N P) (vonNeumannTensor M P) G ∧
      (∀ a ∈ M, ∀ b ∈ P, G (HilbertTensor.map a b) = HilbertTensor.map (E a) b) ∧
      ∀ c : ℝ, (∀ x ∈ M, 0 ≤ x → c • x ≤ E x) →
        ∀ x ∈ vonNeumannTensor M P, 0 ≤ x → c • x ≤ G x := by
  obtain ⟨W, hW⟩ := exists_unitary e hs hs₁ hsum
  have hsM (k) : s k ∈ M := hE.le (hsN k)
  have hM (X) (hX : X ∈ vonNeumannTensor M P) : W.conjStarAlgEquiv X ∈ M := conj_mem hW hsM hX
  obtain ⟨hG, hc⟩ := hE.transport W (vonNeumannTensor_mono hE.le le_rfl) hM
    (fun X hX ↦ conj_mem hW hsN hX) fun X hX ↦ by
      refine mem_of_commute_commutant (fun c hc ↦ ?_) fun d hd ↦ ?_
      · refine .of_map (f := W.conjStarAlgEquiv) (EquivLike.injective _) ?_
        rw [StarAlgEquiv.apply_symm_apply, conj_map_one hW hsN hc]
        exact (VonNeumannAlgebra.mem_commutant_iff.mp hc _ (hE.mem _ (hM X hX))).symm
      · refine .of_map (f := W.conjStarAlgEquiv) (EquivLike.injective _) ?_
        rw [StarAlgEquiv.apply_symm_apply]
        -- `1 ⊗ d` is conjugate to an element of `N`, and `E` is a bimodule map
        have hu := conj_mem hW hsN (map_mem (one_mem N) hd)
        have h := congrArg E ((commute_map_of_mem' hd hX).map W.conjStarAlgEquiv).eq
        have h₁ := hE.bimodule _ hu _ (hM X hX) 1 (one_mem N)
        have h₂ := hE.bimodule 1 (one_mem N) _ (hM X hX) _ hu
        rw [mul_one, mul_one] at h₁
        rw [one_mul, one_mul] at h₂
        exact h₁.symm.trans (h.trans h₂)
  refine ⟨_, hG, fun a ha b hb ↦ ?_, hc⟩
  refine (StarAlgEquiv.symm_apply_eq _).mpr (eq_of_entries hsum fun k l ↦ ?_)
  rw [← hE.bimodule _ (star_mem (hsN k)) _ (hM _ (map_mem ha hb)) _ (hsN l),
    star_mul_conj_map_mul hW, hE.map_smul _ a ha, star_mul_conj_map_mul hW]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The flip exchanges the factors of a tensor product of operators. -/
private theorem conj_comm_map (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    HilbertTensor.comm.conjStarAlgEquiv (HilbertTensor.map a b) = HilbertTensor.map b a := by
  refine HilbertTensor.ext_tmul fun y x ↦ ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← HilbertTensor.comm_tmul x y,
    LinearIsometryEquiv.symm_apply_apply, HilbertTensor.map_tmul, HilbertTensor.comm_tmul,
    HilbertTensor.comm_tmul, HilbertTensor.map_tmul]

private theorem conj_comm_mem {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K}
    {X : H ⊗̂ K →L[ℂ] H ⊗̂ K} (hX : X ∈ vonNeumannTensor A B) :
    HilbertTensor.comm.conjStarAlgEquiv X ∈ vonNeumannTensor B A := by
  refine mem_vonNeumannTensor_iff.mpr fun C hB hA ↦ ?_
  obtain ⟨D, rfl⟩ := EquivLike.surjective (HilbertTensor.comm (E := H) (F := K)).conjStarAlgEquiv C
  refine (mem_vonNeumannTensor_iff.mp hX D (fun a ha ↦ ?_) fun b hb ↦ ?_).map _
  · refine .of_map (f := HilbertTensor.comm.conjStarAlgEquiv) (EquivLike.injective _) ?_
    rw [conj_comm_map]
    exact hA a ha
  · refine .of_map (f := HilbertTensor.comm.conjStarAlgEquiv) (EquivLike.injective _) ?_
    rw [conj_comm_map]
    exact hB b hb

private theorem conj_comm_symm_mem {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K}
    {Y : K ⊗̂ H →L[ℂ] K ⊗̂ H} (hY : Y ∈ vonNeumannTensor B A) :
    HilbertTensor.comm.conjStarAlgEquiv.symm Y ∈ vonNeumannTensor A B := by
  have h : (HilbertTensor.comm (E := H) (F := K)).conjStarAlgEquiv.symm Y =
      (HilbertTensor.comm (E := K) (F := H)).conjStarAlgEquiv Y := by
    refine (StarAlgEquiv.symm_apply_eq _).mpr (ContinuousLinearMap.ext fun z ↦ ?_)
    let f : K ⊗̂ H →L[ℂ] H ⊗̂ K := HilbertTensor.comm.toContinuousLinearEquiv.toContinuousLinearMap
    let g : H ⊗̂ K →L[ℂ] K ⊗̂ H := HilbertTensor.comm.toContinuousLinearEquiv.toContinuousLinearMap
    have hgf : g ∘L f = .id ℂ _ := HilbertTensor.ext_tmul fun x y ↦ by simp [f, g]
    have hc (z : K ⊗̂ H) : HilbertTensor.comm (HilbertTensor.comm z) = z :=
      DFunLike.congr_fun hgf z
    have hs (z : K ⊗̂ H) : (HilbertTensor.comm (E := H) (F := K)).symm z =
        HilbertTensor.comm z := by rw [LinearIsometryEquiv.symm_apply_eq, hc]
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hs, hc,
      LinearIsometryEquiv.symm_apply_apply]
  exact h ▸ conj_comm_mem hY

/-- The same with the expectation in the second factor. `module: tensor-expectation.left` -/
theorem IsNormalExpectation.exists_tensor_left {N M : VonNeumannAlgebra K}
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)} (hE : IsNormalExpectation N M E) {ι : Type*}
    (e : HilbertBasis ι ℂ H) (s : ι → K →L[ℂ] K) (hsN : ∀ i, s i ∈ N)
    (hs : Pairwise fun i j ↦ star (s i) * s j = 0) (hs₁ : ∀ i, star (s i) * s i = 1)
    (hsum : ∀ ξ, HasSum (fun i ↦ s i (star (s i) ξ)) ξ) (P : VonNeumannAlgebra H) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor P N) (vonNeumannTensor P M) G ∧
      (∀ a ∈ P, ∀ b ∈ M, G (HilbertTensor.map a b) = HilbertTensor.map a (E b)) ∧
      ∀ c : ℝ, (∀ x ∈ M, 0 ≤ x → c • x ≤ E x) →
        ∀ x ∈ vonNeumannTensor P M, 0 ≤ x → c • x ≤ G x := by
  obtain ⟨F, hF, hF', hFc⟩ := hE.exists_tensor_right e s hsN hs hs₁ hsum P
  obtain ⟨hG, hc⟩ := hF.transport HilbertTensor.comm (vonNeumannTensor_mono le_rfl hE.le)
    (fun X ↦ conj_comm_mem) (fun X ↦ conj_comm_mem)
    fun X hX ↦ conj_comm_symm_mem (hF.mem _ (conj_comm_mem hX))
  refine ⟨_, hG, fun a ha b hb ↦ ?_, fun c h ↦ hc c (hFc c h)⟩
  refine (StarAlgEquiv.symm_apply_eq _).mpr ?_
  rw [conj_comm_map, conj_comm_map, hF' b hb a ha]

/-- The tensor product of two normal conditional expectations is a normal conditional expectation,
and the Pimsner-Popa constants multiply, if each of the smaller algebras contains isometries with
orthogonal ranges that sum to `1`, indexed by a Hilbert basis of the other space.
`module: tensor-expectation.both` -/
theorem IsNormalExpectation.exists_tensor {N₁ M₁ : VonNeumannAlgebra H}
    {N₂ M₂ : VonNeumannAlgebra K} {E₁ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {E₂ : (K →L[ℂ] K) → (K →L[ℂ] K)} (h₁ : IsNormalExpectation N₁ M₁ E₁)
    (h₂ : IsNormalExpectation N₂ M₂ E₂) {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ K) (s : κ → H →L[ℂ] H) (t : ι → K →L[ℂ] K) (hsN : ∀ k, s k ∈ N₁)
    (htN : ∀ i, t i ∈ N₂) (hs : Pairwise fun k l ↦ star (s k) * s l = 0)
    (ht : Pairwise fun i j ↦ star (t i) * t j = 0) (hs₁ : ∀ k, star (s k) * s k = 1)
    (ht₁ : ∀ i, star (t i) * t i = 1) (hssum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ)
    (htsum : ∀ η, HasSum (fun i ↦ t i (star (t i) η)) η) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor N₁ N₂) (vonNeumannTensor M₁ M₂) G ∧
      (∀ a ∈ M₁, ∀ b ∈ M₂, G (HilbertTensor.map a b) = HilbertTensor.map (E₁ a) (E₂ b)) ∧
      ∀ c₁ c₂ : ℝ, 0 ≤ c₂ → (∀ x ∈ M₁, 0 ≤ x → c₁ • x ≤ E₁ x) →
        (∀ x ∈ M₂, 0 ≤ x → c₂ • x ≤ E₂ x) →
          ∀ x ∈ vonNeumannTensor M₁ M₂, 0 ≤ x → (c₁ * c₂) • x ≤ G x := by
  obtain ⟨G₁, hG₁, hG₁', hc₁⟩ := h₁.exists_tensor_right e s hsN hs hs₁ hssum M₂
  obtain ⟨G₂, hG₂, hG₂', hc₂⟩ := h₂.exists_tensor_left d t htN ht ht₁ htsum N₁
  refine ⟨G₂ ∘ G₁, (hG₁.comp hG₂ (a := 0) (b := 0) le_rfl (fun x hx hx₀ ↦ ?_) fun x hx hx₀ ↦ ?_).1,
    fun a ha b hb ↦ ?_, fun c₁ c₂ hc h h' ↦ (hG₁.comp hG₂ hc (hc₁ c₁ h) (hc₂ c₂ h')).2⟩
  · rw [zero_smul]
    exact hG₁.nonneg x hx hx₀
  · rw [zero_smul]
    exact hG₂.nonneg x hx hx₀
  · rw [Function.comp_apply, hG₁' a ha b hb, hG₂' _ (h₁.mem a ha) b hb]

end CftAnyons
