/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.TypeIFactor
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import CftAnyons.ForMathlib.LinearIsometryRestrict
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.GradedTensorFock
import CftAnyons.Results.Fermion.ShaleStinespring

/-!
# A type I factor between two even algebras

Let `R : h ≃ h ⊕ h` be a real-linear isometry with square summable defects that maps `V` to the
second and `W` to the first summand. Its implementer `U : F ≃ F ⊗̂ F` carries the products of two
fields of `V` to `1 ⊗ B` and those of `W` to `B ⊗ 1`. It carries the parity `P` to `±P ⊗ P`.

Let `C` be the field of a unit vector that is real orthogonal to `V`. The unitary that is `1` on one
half of the first factor and `1 ⊗ C` on the other carries `±P ⊗ P` to `1 ⊗ P`. After it, the even
part `H` of `F` goes to `F ⊗̂ H`, and the operators `1 ⊗ T` on `F ⊗̂ H` form the type I factor.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

universe u

/-- The operators that a unitary `X : H ≃ K₂ ⊗̂ K₁` carries to the operators `1 ⊗ d` form a type I
factor. -/
private theorem exists_isTypeIFactor {H K₁ K₂ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] (X : H ≃ₗᵢ[ℂ] K₂ ⊗̂ K₁) :
    ∃ N : VonNeumannAlgebra H, IsTypeIFactor N ∧
      ∀ T, T ∈ N ↔ ∃ d : K₁ →L[ℂ] K₁, ∀ x, X (T x) = HilbertTensor.map 1 d (X x) := by
  let φ := X.conjStarAlgEquiv
  let S : Set (H →L[ℂ] H) := Set.range fun a : K₂ →L[ℂ] K₂ ↦ φ.symm (HilbertTensor.map a 1)
  let N : VonNeumannAlgebra H :=
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ S
      centralizer_centralizer' := by
        change (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)).centralizer.centralizer =
          ↑(StarSubalgebra.centralizer ℂ S)
        simp only [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer] }
  have hconj (T : H →L[ℂ] H) (D : K₂ ⊗̂ K₁ →L[ℂ] K₂ ⊗̂ K₁) :
      φ T = D ↔ ∀ x, X (T x) = D (X x) := by
    refine ⟨fun h x ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
    · rw [← h]
      simp [φ]
    · simpa [φ] using h (X.symm y)
  have hmem (T : H →L[ℂ] H) : T ∈ N ↔ ∃ d : K₁ →L[ℂ] K₁, φ T = HilbertTensor.map 1 d := by
    change T ∈ StarSubalgebra.centralizer ℂ S ↔ _
    rw [StarSubalgebra.mem_centralizer_iff]
    refine ⟨fun h ↦ HilbertTensor.exists_eq_map_one_left fun a ↦ ?_, ?_⟩
    · have := congrArg φ (h _ ⟨a, rfl⟩).1
      rwa [map_mul, map_mul, φ.apply_symm_apply] at this
    · rintro ⟨d, hd⟩ _ ⟨a, rfl⟩
      have key (a : K₂ →L[ℂ] K₂) :
          φ.symm (HilbertTensor.map a 1) * T = T * φ.symm (HilbertTensor.map a 1) :=
        EquivLike.injective φ (by
          rw [map_mul, map_mul, φ.apply_symm_apply, hd, HilbertTensor.map_mul_map,
            HilbertTensor.map_mul_map, one_mul, mul_one, one_mul, mul_one])
      refine ⟨key a, ?_⟩
      rw [← map_star, HilbertTensor.star_map, star_one]
      exact key (star a)
  refine ⟨N, ⟨K₁, K₂, _, _, inferInstance, _, _, inferInstance, X.trans HilbertTensor.comm,
    fun T ↦ ?_⟩, fun T ↦ by simp only [hmem, hconj]⟩
  rw [hmem]
  refine exists_congr fun d ↦ ?_
  have hflip (z : K₂ ⊗̂ K₁) :
      HilbertTensor.comm (HilbertTensor.map (1 : K₂ →L[ℂ] K₂) d z) =
        HilbertTensor.map d (1 : K₂ →L[ℂ] K₂) (HilbertTensor.comm z) :=
    DFunLike.congr_fun (HilbertTensor.comm_natural 1 d) z
  rw [hconj]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun y ↦ ?_, fun h x ↦ ?_⟩
  · simp [h, hflip]
  · refine HilbertTensor.comm.injective ?_
    rw [hflip]
    simpa using DFunLike.congr_fun h (HilbertTensor.comm (X x))

section twist

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The spectral projections `Q` and `Q'` of `σ P` for a self-adjoint unitary `P` and a sign `σ`. -/
private theorem exists_halves {P : F →L[ℂ] F} (hPs : IsSelfAdjoint P) (hP : ∀ x, P (P x) = x)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : ∃ Q Q' : F →L[ℂ] F, star Q = Q ∧ star Q' = Q' ∧
      (∀ x, Q x + Q' x = x) ∧ (∀ x, Q (Q x) = Q x) ∧ (∀ x, Q' (Q' x) = Q' x) ∧
      (∀ x, Q (Q' x) = 0) ∧ (∀ x, Q' (Q x) = 0) ∧
      (∀ x, σ • Q (P x) = Q x) ∧ (∀ x, σ • Q' (P x) = -Q' x) ∧
      ∀ B : F →L[ℂ] F, B * P = P * B → ∀ x, Q (B x) = B (Q x) ∧ Q' (B x) = B (Q' x) := by
  refine ⟨(2⁻¹ : ℂ) • (1 + σ • P), (2⁻¹ : ℂ) • (1 - σ • P), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun B hB x ↦ ?_⟩
  · rcases hσ with rfl | rfl <;> simp [hPs.star_eq]
  · rcases hσ with rfl | rfl <;> simp [hPs.star_eq]
  iterate 7
    · intro x
      rcases hσ with rfl | rfl <;>
        simp only [smul_apply, add_apply, sub_apply, one_apply_eq_self, map_add, map_sub, map_smul,
          hP] <;> module
  · have hB' : P (B x) = B (P x) := (DFunLike.congr_fun hB x).symm
    simp [hB']

/-- For anticommuting self-adjoint unitaries `P` and `C` and a sign `σ` there is a unitary `Θ` that
carries `σ P ⊗ P` to `1 ⊗ P`. It commutes with `1 ⊗ B` if `B` commutes with `C`, and with `B ⊗ 1` if
`B` commutes with `P`. -/
private theorem exists_twist {P C : F →L[ℂ] F} (hPs : IsSelfAdjoint P) (hP : P * P = 1)
    (hCs : IsSelfAdjoint C) (hC : C * C = 1) (hPC : P * C = -(C * P)) {σ : ℂ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ Θ : F ⊗̂ F ≃ₗᵢ[ℂ] F ⊗̂ F,
      (∀ z, Θ (σ • HilbertTensor.map P P z) = HilbertTensor.map 1 P (Θ z)) ∧
      (∀ B : F →L[ℂ] F, B * C = C * B →
        ∀ z, Θ (HilbertTensor.map 1 B z) = HilbertTensor.map 1 B (Θ z)) ∧
      ∀ B : F →L[ℂ] F, B * P = P * B →
        ∀ z, Θ (HilbertTensor.map B 1 z) = HilbertTensor.map B 1 (Θ z) := by
  have hC' (x) : C (C x) = x := DFunLike.congr_fun hC x
  have hPC' (x) : P (C x) = -C (P x) := DFunLike.congr_fun hPC x
  obtain ⟨Q, Q', hQs, hQs', hadd, hQQ, hQQ', h₀, h₀', hQP, hQP', hQB⟩ :=
    exists_halves hPs (fun x ↦ DFunLike.congr_fun hP x) hσ
  let T : F ⊗̂ F →L[ℂ] F ⊗̂ F := HilbertTensor.map Q 1 + HilbertTensor.map Q' C
  have hT (x y) : T (tmul x y) = tmul (Q x) y + tmul (Q' x) (C y) := by simp [T]
  have hTs : star T = T := by simp [T, HilbertTensor.star_map, hQs, hQs', hCs.star_eq]
  have hTT : T * T = 1 := HilbertTensor.ext_tmul fun x y ↦ by
    rw [mul_apply_eq_comp, hT, map_add, hT, hT, hQQ, h₀, h₀', hQQ', hC']
    simp [← add_apply, ← map_add, hadd]
  refine ⟨Unitary.linearIsometryEquiv ⟨T, Unitary.mem_iff.2 (by simp [hTs, hTT])⟩, ?_, ?_, ?_⟩
  · refine fun z ↦ DFunLike.congr_fun (f := T ∘L (σ • HilbertTensor.map P P))
      (g := HilbertTensor.map 1 P ∘L T) (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    have h₁ : σ • T (tmul (P x) (P y)) =
        tmul (σ • Q (P x)) (P y) + tmul (σ • Q' (P x)) (C (P y)) := by
      simp [hT]
    simpa [hT, hPC', hQP, hQP'] using h₁
  · refine fun B hB z ↦ DFunLike.congr_fun (f := T ∘L HilbertTensor.map 1 B)
      (g := HilbertTensor.map 1 B ∘L T) (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    have hB' : B (C y) = C (B y) := DFunLike.congr_fun hB y
    simp [hT, hB']
  · refine fun B hB z ↦ DFunLike.congr_fun (f := T ∘L HilbertTensor.map B 1)
      (g := HilbertTensor.map B 1 ∘L T) (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    simp [hT, (hQB B hB x).1, (hQB B hB x).2]

end twist

section implementer

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The implementer `U : F ≃ F ⊗̂ F` of `R` carries the parity to `±P ⊗ P`, the products of two
fields of `V` to `1 ⊗ B`, and those of `W` to `B ⊗ 1`. -/
private theorem exists_tensor_implementer (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hPs : IsSelfAdjoint P) (hP : P * P = 1) (hPΩ : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P))
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    ∃ (U : F ≃ₗᵢ[ℂ] F ⊗̂ F) (σ : ℂ), (σ = 1 ∨ σ = -1) ∧
      (∀ x, U (P x) = σ • HilbertTensor.map P P (U x)) ∧
      (∀ f g, R f = WithLp.toLp 2 (0, f) → R g = WithLp.toLp 2 (0, g) →
        ∀ x, U (c f (c g x)) = HilbertTensor.map 1 (c f * c g) (U x)) ∧
      ∀ f g, R f = WithLp.toLp 2 (f, 0) → R g = WithLp.toLp 2 (g, 0) →
        ∀ x, U (c f (c g x)) = HilbertTensor.map (c f * c g) 1 (U x) := by
  obtain ⟨c', hc', hc'f⟩ := hc.exists_tensor hc hPs hP hPΩ hPc
  obtain ⟨U, hU⟩ := hc.exists_implementer hc' R e hR
  have hP' (x) : P (P x) = x := DFunLike.congr_fun hP x
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hr (f : h) : c' (WithLp.toLp 2 (0, f)) = HilbertTensor.map P (c f) := by
    rw [hc'f, map_zero, HilbertTensor.map_eq_zero_iff.2 (.inl rfl), zero_add]
  have hl (f : h) : c' (WithLp.toLp 2 (f, 0)) = HilbertTensor.map (c f) 1 := by
    rw [hc'f, map_zero, HilbertTensor.map_eq_zero_iff.2 (.inr rfl), add_zero]
  -- `P ⊗ P` anticommutes with the field of the tensor product
  let Γ := HilbertTensor.map P P
  have hΓ (v) (z : F ⊗̂ F) : Γ (c' v z) = -c' v (Γ z) := by
    refine DFunLike.congr_fun (f := Γ ∘L c' v) (g := -(c' v ∘L Γ))
      (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    rw [show v = WithLp.toLp 2 (v.fst, v.snd) from rfl, comp_apply, neg_apply, comp_apply, hc'f]
    simp [Γ, hPc', hP', add_comm]
  have hΓΓ (z) : Γ (Γ z) = z := by
    refine DFunLike.congr_fun (f := Γ ∘L Γ) (g := 1) (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    simp [Γ, hP']
  obtain ⟨σ, hσ⟩ := hc.eq_smul_one
    (T := (U.symm : F ⊗̂ F →L[ℂ] F) ∘L Γ ∘L (U : F →L[ℂ] F ⊗̂ F) ∘L P) fun f ↦
      ContinuousLinearMap.ext fun x ↦ U.injective (by simp [hPc', hU, hΓ])
  have hσ' (x) : Γ (U x) = σ • U (P x) := by
    simpa [hP'] using congrArg U (DFunLike.congr_fun hσ (P x))
  have hσ₂ : σ * σ = 1 := by
    have h₁ := hΓΓ (U Ω)
    rw [hσ', map_smul, hσ', hP', smul_smul] at h₁
    have hΩ : U Ω ≠ 0 := by
      rw [← norm_ne_zero_iff, U.norm_map, hc.norm_vacuum]
      exact one_ne_zero
    exact smul_left_injective ℂ hΩ (by simpa using h₁)
  refine ⟨U, σ, mul_self_eq_one_iff.1 hσ₂, fun x ↦ ?_, fun f g hf hg x ↦ ?_, fun f g hf hg x ↦ ?_⟩
  · change _ = σ • Γ (U x)
    rw [hσ', smul_smul, hσ₂, one_smul]
  · rw [hU, hU, hf, hg, hr, hr, ← mul_apply_eq_comp, HilbertTensor.map_mul_map, hP]
  · rw [hU, hU, hf, hg, hl, hl, ← mul_apply_eq_comp, HilbertTensor.map_mul_map, one_mul]

/-- The isometry `1 ⊗ j`. Its range is the space of the fixed vectors of `1 ⊗ P` if the range of `j`
is that of `P`. -/
private theorem exists_lTensor {j : H →ₗᵢ[ℂ] F} {P : F →L[ℂ] F}
    (hj : ∀ x, x ∈ Set.range j ↔ P x = x)
    (hj' : ∀ x, x ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ P x = -x) (hP : ∀ x, P (P x) = x) :
    ∃ J : F ⊗̂ H →ₗᵢ[ℂ] F ⊗̂ F, (∀ z, J z = HilbertTensor.map 1 j.toContinuousLinearMap z) ∧
      ∀ z, z ∈ Set.range J ↔ HilbertTensor.map 1 P z = z := by
  let a := j.toContinuousLinearMap
  have ha : adjoint a ∘L a = 1 := a.norm_map_iff_adjoint_comp_self.1 j.norm_map
  have haa (x) : a (adjoint a x) = (2⁻¹ : ℂ) • (x + P x) := by
    obtain ⟨y, hy⟩ := (hj ((2⁻¹ : ℂ) • (x + P x))).2 (by simp [hP, add_comm])
    have h₀ : adjoint a ((2⁻¹ : ℂ) • (x - P x)) = 0 := by
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [adjoint_inner_right, inner_zero_right]
      refine (hj' _).2 ?_ (a w) ⟨w, rfl⟩
      simp only [map_smul, map_sub, hP]
      module
    have hx : x = a y + (2⁻¹ : ℂ) • (x - P x) := by
      change x = j y + _
      rw [hy]
      module
    have h₁ : adjoint a (a y) = y := DFunLike.congr_fun ha y
    conv_lhs => rw [hx, map_add, h₀, add_zero, h₁]
    exact hy
  let J : F ⊗̂ H →ₗᵢ[ℂ] F ⊗̂ F :=
    ⟨(HilbertTensor.map 1 a).toLinearMap, (norm_map_iff_adjoint_comp_self _).2 (by
      rw [HilbertTensor.adjoint_map, ← HilbertTensor.map_comp, ha]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [← star_eq_adjoint])⟩
  have hJ (z) : J z = HilbertTensor.map 1 a z := rfl
  refine ⟨J, hJ, fun z ↦ ⟨?_, fun hz ↦ ⟨HilbertTensor.map 1 (adjoint a) z, ?_⟩⟩⟩
  · rintro ⟨z, rfl⟩
    refine DFunLike.congr_fun (f := HilbertTensor.map 1 P ∘L HilbertTensor.map 1 a)
      (g := HilbertTensor.map 1 a) (HilbertTensor.ext_tmul fun x y ↦ ?_) z
    have : P (a y) = a y := (hj _).1 ⟨y, rfl⟩
    simp [this]
  · let I : F →L[ℂ] F := 1
    have h₁ : HilbertTensor.map I a (HilbertTensor.map I (adjoint a) z) =
        (2⁻¹ : ℂ) • (z + HilbertTensor.map I P z) :=
      DFunLike.congr_fun (f := HilbertTensor.map I a ∘L HilbertTensor.map I (adjoint a))
        (g := (2⁻¹ : ℂ) • ((1 : F ⊗̂ F →L[ℂ] F ⊗̂ F) + HilbertTensor.map I P))
        (HilbertTensor.ext_tmul fun x y ↦ by simp [haa, I]) z
    rw [hJ, h₁, hz]
    module

end implementer

/-- A type I factor lies between the even algebra of `V` and the commutant of the even algebra of
`W`, if a real-linear isometry `R : h ≃ h ⊕ h` with square summable defects maps `V` to the second
and `W` to the first summand and a unit vector is real orthogonal to `V`.
`module: even-split.split` -/
theorem exists_isTypeIFactor_evenAlgebra
    {h : Type*} {F H : Type u} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) {V W : Set h}
    (hV : ∀ f ∈ V, R f = WithLp.toLp 2 (0, f)) (hW : ∀ f ∈ W, R f = WithLp.toLp 2 (f, 0))
    {g₀ : h} (hg₀ : ‖g₀‖ = 1) (hg₀V : ∀ f ∈ V, (inner ℂ f g₀).re = 0) :
    ∃ N : VonNeumannAlgebra H, IsTypeIFactor N ∧ evenAlgebra c j V ≤ N ∧
      N ≤ (evenAlgebra c j W).commutant := by
  obtain ⟨P, hPs, hP, hPΩ, hPc⟩ := hc.exists_parity
  obtain ⟨U, σ, hσ, hUP, hUV, hUW⟩ := exists_tensor_implementer hc hPs hP hPΩ hPc R e hR
  have hPB (f g : h) : c f * c g * P = P * (c f * c g) := by
    rw [← mul_assoc P, hPc, neg_mul, mul_assoc (c f) P, hPc, mul_neg, neg_neg, mul_assoc]
  have hCB {f : h} (hf : f ∈ V) : c f * c g₀ = -(c g₀ * c f) := by
    have := hc.anticomm f g₀
    rw [hg₀V f hf, mul_zero, Complex.ofReal_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨Θ, hΘP, hΘV, hΘW⟩ := exists_twist hPs hP (hc.isSelfAdjoint g₀)
    (by simp [hc.mul_self, hg₀]) (hPc g₀) hσ
  have hr := hc.mem_range_iff hj hPΩ hPc
  obtain ⟨J, hJ, hJr⟩ := exists_lTensor (fun x ↦ (hr x).1) (fun x ↦ (hr x).2)
    fun x ↦ DFunLike.congr_fun hP x
  obtain ⟨X, hX⟩ := (U.trans Θ).exists_restrict (j := j) (j₂ := J) fun x ↦ by
    rw [hJr, (hr x).1, LinearIsometryEquiv.trans_apply, ← hΘP, ← hUP, Θ.injective.eq_iff,
      U.injective.eq_iff]
  replace hX (x) : J (X x) = Θ (U (j x)) := hX x
  -- the generators, as operators on `H`
  let B (f g : h) : H →L[ℂ] H :=
    adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap
  have hB (f g x) : j (B f g x) = c f (c g (j x)) :=
    apply_adjoint_generator (hj.apply_mem_range hc) f g x
  have hXV (f) (hf : f ∈ V) (g) (hg : g ∈ V) (x) :
      X (B f g x) = HilbertTensor.map 1 (B f g) (X x) := J.injective (by
    have hBC : c f * c g * c g₀ = c g₀ * (c f * c g) := by
      rw [mul_assoc, hCB hg, mul_neg, ← mul_assoc, hCB hf, neg_mul, neg_neg, mul_assoc]
    rw [hX, hB, hUV f g (hV f hf) (hV g hg), hΘV _ hBC, ← hX, hJ, hJ]
    refine DFunLike.congr_fun
      (f := HilbertTensor.map 1 (c f * c g) ∘L HilbertTensor.map 1 j.toContinuousLinearMap)
      (g := HilbertTensor.map 1 j.toContinuousLinearMap ∘L HilbertTensor.map 1 (B f g))
      (HilbertTensor.ext_tmul fun x y ↦ ?_) (X x)
    simpa using congrArg (tmul x) (hB f g y).symm)
  have hXW (f) (hf : f ∈ W) (g) (hg : g ∈ W) (x) :
      X (B f g x) = HilbertTensor.map (c f * c g) 1 (X x) := J.injective (by
    rw [hX, hB, hUW f g (hW f hf) (hW g hg), hΘW _ (hPB f g), ← hX, hJ, hJ]
    exact DFunLike.congr_fun
      (f := HilbertTensor.map (c f * c g) 1 ∘L HilbertTensor.map 1 j.toContinuousLinearMap)
      (g := HilbertTensor.map 1 j.toContinuousLinearMap ∘L HilbertTensor.map (c f * c g) 1)
      (HilbertTensor.ext_tmul fun x y ↦ by simp) (X x))
  obtain ⟨N, hN, hmem⟩ := exists_isTypeIFactor X
  refine ⟨N, hN, evenAlgebra_le fun f hf g hg ↦ (hmem _).2 ⟨B f g, hXV f hf g hg⟩, fun T hT ↦ ?_⟩
  obtain ⟨S, hS⟩ := (hmem T).1 hT
  refine (mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc) W T).2 fun f hf g hg x ↦ ?_
  refine (hB f g (T x)).symm.trans (congrArg j (X.injective ?_))
  change X (B f g (T x)) = X (T (B f g x))
  rw [hXW f hf g hg, hS, hS, hXW f hf g hg, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul, mul_one, one_mul, mul_one]

end CftAnyons
