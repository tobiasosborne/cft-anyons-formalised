/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.ForMathlib.DiagonalBounds
import CftAnyons.ForMathlib.IsometryBlockExp
import CftAnyons.ForMathlib.OperatorTraceEigenbasis
import CftAnyons.ForMathlib.OrthonormalDiagonalAlgebra
import CftAnyons.ForMathlib.PowMulExpNegSq
import CftAnyons.ForMathlib.ScalarOfCommute
import CftAnyons.ForMathlib.ZModPlaneWave

/-!
# A finite spin tower with non-trivial dynamics

The structures `CyclicVectorCode` and `FiniteSpinTower` are inhabited by one two-level example in
which both the rotation and the time evolution are non-scalar. The net on `ℂ²` has scalar local
algebras and vacuum `e₀`. The rotation by `x` turns is `diag(1, e^{2πix})` and the heat is
`diag(1, e⁻¹)`. Stage `k` has `n = 2 ^ k` bins with two letters. The vacuum is encoded
as the word of zeros and `e₁` as the plane wave `n^{-1/2} ∑ j, e^{-2πij/n} |j⟩` of a single flipped
letter. The refinement circuits have no gates and map each encoding exactly to the next one. The
energy is `0` on the vacuum, `1` on the wave and `(3 + 2n)²` on the orthogonal complement of the
code.

A second example has non-scalar local algebras: the constant net of the diagonal matrices on `ℂ²`
with trivial rotations. Its codes are the constant words, refined by doubling every letter.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

/-! ### Diagonal operators on two levels -/

private abbrev Two := EuclideanSpace ℂ (Fin 2)

private noncomputable abbrev lev : OrthonormalBasis (Fin 2) ℂ Two :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private theorem two_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {U V : Two →L[ℂ] F}
    (h₀ : U (lev 0) = V (lev 0)) (h₁ : U (lev 1) = V (lev 1)) : U = V :=
  lev.continuousLinearMap_ext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

private noncomputable def diag (a b : ℂ) : Two →L[ℂ] Two := lev.diagonalCLM ![a, b]

private theorem diag_zero (a b : ℂ) : diag a b (lev 0) = a • lev 0 :=
  lev.diagonalCLM_apply_basis _ 0

private theorem diag_one (a b : ℂ) : diag a b (lev 1) = b • lev 1 :=
  lev.diagonalCLM_apply_basis _ 1

private theorem diag_mul (a b c d : ℂ) : diag a b * diag c d = diag (a * c) (b * d) := by
  rw [diag, diag, diag, lev.diagonalCLM_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem diag_one_one : diag 1 1 = 1 := by
  rw [← lev.diagonalCLM_one, diag]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem star_diag (a b : ℂ) : star (diag a b) = diag (star a) (star b) := by
  rw [diag, diag, lev.star_diagonalCLM]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem diag_commute (a b c d : ℂ) : Commute (diag a b) (diag c d) := by
  rw [Commute, SemiconjBy, diag_mul, diag_mul, mul_comm a, mul_comm b]

private theorem diag_ofReal (a b : ℝ) : diag a b = lev.diagonalCLM fun i ↦ (![a, b] i : ℂ) := by
  rw [diag]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem diag_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ diag a b := by
  rw [diag_ofReal]
  exact lev.diagonalCLM_nonneg (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

private theorem diag_le_smul_one {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    diag a b ≤ (c : ℂ) • 1 := by
  rw [diag_ofReal]
  exact lev.diagonalCLM_le_smul_one (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

private theorem exp_smul_diag (z a b : ℂ) :
    exp (z • diag a b) = diag (Complex.exp (z * a)) (Complex.exp (z * b)) := by
  rw [diag, diag, lev.smul_diagonalCLM, lev.exp_diagonalCLM]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem diag_ne_smul_one {a b : ℂ} (h : a ≠ b) (z : ℂ) : diag a b ≠ z • 1 := by
  intro he
  have hv (i : Fin 2) : lev i ≠ 0 := lev.toBasis.ne_zero i
  have h₀ := DFunLike.congr_fun he (lev 0)
  have h₁ := DFunLike.congr_fun he (lev 1)
  rw [diag_zero, smul_apply, one_apply_eq_self] at h₀
  rw [diag_one, smul_apply, one_apply_eq_self] at h₁
  exact h ((smul_left_injective ℂ (hv 0) h₀).trans (smul_left_injective ℂ (hv 1) h₁).symm)

/-! ### The net, its rotations and its heat -/

private noncomputable def scalars : VonNeumannAlgebra Two :=
  VonNeumannAlgebra.commutant
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := Set.eq_univ_of_forall fun _ _ h ↦ (h _ (Set.mem_univ _)).symm }

private theorem commute_of_mem_scalars {a : Two →L[ℂ] Two} (ha : a ∈ scalars) (b : Two →L[ℂ] Two) :
    Commute b a :=
  VonNeumannAlgebra.mem_commutant_iff.mp ha b (Set.mem_univ b)

private noncomputable def twoNet : CircleNet Two where
  algebras := ⟨fun _ ↦ scalars, fun _ _ _ ↦ le_rfl⟩
  locality _ _ _ _ hb := commute_of_mem_scalars hb _
  vacuum := lev 0
  vacuum_norm := lev.norm_eq_one 0

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

private theorem star_phase_mul (x : ℝ) : star (phase x) * phase x = 1 := by
  rw [phase, RCLike.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

private noncomputable def rot (x : ℝ) : unitary (Two →L[ℂ] Two) :=
  ⟨diag 1 (phase x), by
    rw [Unitary.mem_iff, star_diag, diag_mul, diag_mul, star_one, mul_one, mul_comm (phase x),
      star_phase_mul, diag_one_one]
    exact ⟨rfl, rfl⟩⟩

private theorem rot_covariant : twoNet.IsRotationCovariant rot where
  map_zero := Subtype.ext (by simp [rot, phase, diag_one_one])
  map_add x y := Subtype.ext (by
    change diag 1 (phase (x + y)) = diag 1 (phase x) * diag 1 (phase y)
    rw [diag_mul, mul_one, phase, phase, phase, ← Complex.exp_add]
    congr 2
    push_cast
    ring)
  map_one := Subtype.ext (by simp [rot, phase, diag_one_one])
  continuous ξ := by
    have h (x : ℝ) : (rot x : Two →L[ℂ] Two) ξ =
        ⟪lev 0, ξ⟫_ℂ • lev 0 + (⟪lev 1, ξ⟫_ℂ * phase x) • lev 1 := by
      conv_lhs => rw [← lev.sum_repr' ξ, Fin.sum_univ_two]
      change diag 1 (phase x) _ = _
      rw [map_add, map_smul, map_smul, diag_zero, diag_one, one_smul, smul_smul]
    simp only [h, phase]
    fun_prop
  vacuum x := (diag_zero _ _).trans (one_smul _ _)
  covariant x I := by
    change _ '' (scalars : Set (Two →L[ℂ] Two)) = (scalars : Set (Two →L[ℂ] Two))
    have h (T : Two →L[ℂ] Two) (hT : T ∈ scalars) :
        (rot x : Two →L[ℂ] Two) * T * star (rot x : Two →L[ℂ] Two) = T := by
      rw [(commute_of_mem_scalars hT _).eq, mul_assoc, Unitary.mul_star_self_of_mem (rot x).2,
        mul_one]
    exact (Set.image_congr h).trans (Set.image_id _)

private noncomputable def heat : Two →L[ℂ] Two := diag (1 : ℝ) (Real.exp (-1) : ℝ)

private theorem heat_zero : heat (lev 0) = ((1 : ℝ) : ℂ) • lev 0 := diag_zero _ _

private theorem heat_one : heat (lev 1) = ((Real.exp (-1) : ℝ) : ℂ) • lev 1 := diag_one _ _

private theorem heat_nonneg : 0 ≤ heat := diag_nonneg zero_le_one (Real.exp_pos _).le

private theorem heat_rpow (t : ℝ) : heat ^ t = diag 1 (Real.exp (-t) : ℝ) := by
  refine two_ext ?_ ?_
  · rw [rpow_apply_of_apply_eq_smul heat_nonneg heat_zero, diag_zero, Real.one_rpow,
      one_smul, one_smul]
  · rw [rpow_apply_of_apply_eq_smul heat_nonneg heat_one, diag_one, ← Real.exp_mul,
      neg_one_mul]
    rfl

private theorem extendedTraceNorm_ne_top (T : Two →L[ℂ] Two) : extendedTraceNorm T ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 2 * ‖T‖ₑ) (by finiteness) ?_
  refine iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦ ?_
  have hn : n ≤ 2 := by simpa using he.linearIndependent.fintype_card_le_finrank
  have hk (k : Fin n) : ‖⟪f k, T (e k)⟫_ℂ‖ₑ ≤ ‖T‖ₑ := by
    have h : ‖⟪f k, T (e k)⟫_ℂ‖ ≤ ‖T‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hf.1 k, one_mul]
      simpa [he.1 k] using T.le_opNorm (e k)
    exact eNorm_le_iff_norm_le.mpr h
  calc
    _ ≤ ∑ _ : Fin n, ‖T‖ₑ := Finset.sum_le_sum fun k _ ↦ hk k
    _ = n * ‖T‖ₑ := by simp
    _ ≤ _ := by gcongr; exact_mod_cast hn

private theorem heat_dynamics : NetDynamics twoNet.vacuum rot heat where
  norm_vacuum := lev.norm_eq_one 0
  nonneg := heat_nonneg
  le_one := by
    have h : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simpa [heat] using diag_le_smul_one le_rfl h
  injective := by
    have h : diag 1 (Real.exp 1 : ℝ) * heat = 1 := by
      rw [heat, diag_mul, ← Complex.ofReal_mul, ← Real.exp_add]
      simp [diag_one_one]
    exact Function.LeftInverse.injective (g := diag 1 (Real.exp 1 : ℝ)) (DFunLike.congr_fun h)
  apply_vacuum := heat_zero.trans (one_smul ℂ _)
  eq_smul_vacuum_of_apply_eq ξ h := by
    refine ⟨⟪lev 0, ξ⟫_ℂ, ?_⟩
    have hξ := (lev.sum_repr' ξ).symm
    rw [Fin.sum_univ_two] at hξ
    have h₁ : ⟪lev 1, ξ⟫_ℂ = 0 := by
      have hs := heat_nonneg.isSelfAdjoint.isSymmetric (lev 1) ξ
      change ⟪heat (lev 1), ξ⟫_ℂ = ⟪lev 1, heat ξ⟫_ℂ at hs
      rw [h, heat_one, inner_smul_left, Complex.conj_ofReal] at hs
      have hne : (Real.exp (-1) : ℂ) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne
      exact (mul_eq_zero.mp (by linear_combination hs :
        ((Real.exp (-1) : ℂ) - 1) * ⟪lev 1, ξ⟫_ℂ = 0)).resolve_left hne
    rwa [h₁, zero_smul, add_zero] at hξ
  extendedTraceNorm_rpow_ne_top _ _ := extendedTraceNorm_ne_top _
  rotation_comp x := diag_commute _ _ _ _

private theorem stripUnitary_heat (t : ℝ) :
    stripUnitary heat t = diag 1 (Complex.exp (t * Complex.I)) := by
  have h := DFunLike.congr_fun (stripUnitary_comp heat t (exists_stripUnitary _ _))
  have hn : IsStarNormal heat := heat_nonneg.isSelfAdjoint.isStarNormal
  refine two_ext ?_ ?_
  · have h₀ := h (lev 0)
    rw [comp_apply, cfc_apply_of_apply_eq_smul _ heat heat_zero hn, heat_zero,
      map_smul] at h₀
    rw [diag_zero]
    simpa using h₀
  · have h₁ := h (lev 1)
    rw [comp_apply, cfc_apply_of_apply_eq_smul _ heat heat_one hn, heat_one,
      map_smul, mul_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_exp] at h₁
    rw [diag_one]
    have he : (Real.exp (-1) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h₂ := smul_right_injective _ he h₁
    simpa using h₂

/-! ### The shift and the plane-wave code -/

section Words

open ZMod (stdAddChar)

variable (n : ℕ) [NeZero n]

private noncomputable abbrev word : HilbertBasis (ZMod n → Fin 2) ℂ (SpinWords n 2) :=
  spinWordBasis n 2

private theorem inner_word (u v : ZMod n → Fin 2) :
    ⟪word n u, word n v⟫_ℂ = if u = v then 1 else 0 :=
  orthonormal_iff_ite.mp (word n).orthonormal u v

private noncomputable def binShift : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((Equiv.addRight (1 : ZMod n)).arrowCongr (Equiv.refl (Fin 2)))).toContinuousLinearEquiv

private theorem isBinShift_binShift : IsBinShift (word n) (binShift n) := by
  intro w
  have h : (Equiv.addRight (1 : ZMod n)).arrowCongr (Equiv.refl (Fin 2)) w = fun i ↦ w (i - 1) :=
    funext fun i ↦ congrArg w (sub_eq_add_neg i 1).symm
  simp only [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply, ← h]
  exact LinearIsometryEquiv.piLpCongrLeft_single _ _ _

private theorem binShift_mem_unitary : binShift n ∈ unitary _ :=
  ⟨(isBinShift_binShift n).adjoint_comp, (isBinShift_binShift n).comp_adjoint⟩

private noncomputable def flip (j : ZMod n) : SpinWords n 2 := word n (Pi.single j 1)

private theorem orthonormal_flip : Orthonormal ℂ (flip n) :=
  (word n).orthonormal.comp _ (Pi.single_left_injective (one_ne_zero (α := Fin 2)))

private noncomputable def wave : SpinWords n 2 :=
  ((√n : ℝ) : ℂ)⁻¹ • ∑ j : ZMod n, stdAddChar (-j) • flip n j

private noncomputable def code : Two →L[ℂ] SpinWords n 2 :=
  (lev.toBasis.constr ℂ ![word n 0, wave n]).toContinuousLinearMap

private theorem code_zero : code n (lev 0) = word n 0 := by
  have h := lev.toBasis.constr_basis ℂ ![word n 0, wave n] 0
  rwa [lev.coe_toBasis] at h

private theorem code_one : code n (lev 1) = wave n := by
  have h := lev.toBasis.constr_basis ℂ ![word n 0, wave n] 1
  rwa [lev.coe_toBasis] at h

private theorem inner_word_zero_wave : ⟪word n 0, wave n⟫_ℂ = 0 := by
  have h (j : ZMod n) : ⟪word n 0, flip n j⟫_ℂ = 0 := by
    rw [flip, inner_word, ite_eq_right]
    exact fun he ↦ one_ne_zero (by simpa using (congrFun he j).symm : (1 : Fin 2) = 0)
  simp only [wave, inner_smul_right, inner_sum, h, mul_zero, Finset.sum_const_zero]

private theorem inner_wave_wave : ⟪wave n, wave n⟫_ℂ = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : ((√n : ℝ) : ℂ) * ((√n : ℝ) : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [wave, inner_smul_left, inner_smul_right,
    ZMod.inner_sum_stdAddChar_neg_smul (orthonormal_flip n), map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ hn]

private theorem code_adjoint_comp : (code n)† ∘L code n = 1 := by
  have h₀ : ⟪wave n, word n 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_word_zero_wave, map_zero]
  have hl (i j : Fin 2) : ⟪lev i, lev j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp lev.orthonormal i j
  refine two_ext ?_ ?_ <;> refine InnerProductSpace.ext_inner_left_basis lev.toBasis ?_ <;>
    simp only [lev.coe_toBasis, Fin.forall_fin_two, comp_apply, adjoint_inner_right, code_zero,
      code_one, one_apply_eq_self, hl, inner_word, inner_word_zero_wave, inner_wave_wave, h₀] <;>
    simp

private theorem binShift_wave : binShift n (wave n) = phase (1 / n) • wave n := by
  have hf (j : ZMod n) : binShift n (flip n j) = flip n (j + 1) := by
    rw [flip, isBinShift_binShift n, flip]
    congr 1
    funext i
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
  have hp : phase (1 / n) = stdAddChar (1 : ZMod n) := by
    have h := ZMod.stdAddChar_coe (N := n) 1
    rw [Int.cast_one] at h
    rw [h, phase]
    push_cast
    ring_nf
  rw [wave, map_smul, ZMod.map_sum_stdAddChar_neg_smul _ hf, hp, smul_comm]

private theorem binShift_comp_code :
    binShift n ∘L code n = code n ∘L (rot (1 / n) : Two →L[ℂ] Two) := by
  change _ = code n ∘L diag 1 (phase (1 / n))
  refine two_ext ?_ ?_
  · rw [comp_apply, comp_apply, diag_zero, one_smul, code_zero, isBinShift_binShift n]
    rfl
  · rw [comp_apply, comp_apply, diag_one, map_smul, code_one, binShift_wave]

end Words

/-! ### The refinement circuit -/

section Circuit

open ZMod (stdAddChar)

private noncomputable def pairCoeff (z : ℂ) (a : Fin 2) (x : Fin 2 × Fin 2) : ℂ :=
  if a = 0 then if x = 0 then 1 else 0 else
    ((√2 : ℝ) : ℂ)⁻¹ * ((if x = (1, 0) then 1 else 0) + z * if x = (0, 1) then 1 else 0)

private theorem hasSum_pairCoeff {z : ℂ} (hz : ‖z‖ = 1) (a a' : Fin 2) :
    HasSum (fun x ↦ starRingEnd ℂ (pairCoeff z a x) * pairCoeff z a' x)
      (if a = a' then 1 else 0) := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hzz : starRingEnd ℂ z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  convert hasSum_fintype (fun x ↦ starRingEnd ℂ (pairCoeff z a x) * pairCoeff z a' x)
  fin_cases a <;> fin_cases a' <;>
    simp [pairCoeff, Fintype.sum_prod_type, Prod.ext_iff]
  linear_combination (-1 - starRingEnd ℂ z * z) * hs - hzz / 2

private theorem prod_pairCoeff_zero {n : ℕ} [NeZero n] (z : ℂ) (u : ZMod n → Fin 2 × Fin 2) :
    ∏ p, pairCoeff z ((0 : ZMod n → Fin 2) p) (u p) = if u = 0 then 1 else 0 := by
  simp [pairCoeff, Finset.prod_ite_zero, funext_iff]

private theorem prod_pairCoeff_single {n : ℕ} [NeZero n] (z : ℂ) (j : ZMod n)
    (u : ZMod n → Fin 2 × Fin 2) :
    ∏ p, pairCoeff z ((Pi.single j 1 : ZMod n → Fin 2) p) (u p) = ((√2 : ℝ) : ℂ)⁻¹ *
      ((if u = Pi.single j (1, 0) then 1 else 0) +
        z * if u = Pi.single j (0, 1) then 1 else 0) := by
  by_cases h : ∀ p ≠ j, u p = 0
  · have hu (x : Fin 2 × Fin 2) : u = Pi.single j x ↔ u j = x := by
      refine ⟨fun he ↦ by simp [he], fun he ↦ funext fun p ↦ ?_⟩
      by_cases hp : p = j
      · subst p; simp [he]
      · simp [h p hp, hp]
    rw [Finset.prod_eq_single j (fun p _ hp ↦ by simp [pairCoeff, hp, h p hp]) (by simp)]
    simp [pairCoeff, hu]
  · push Not at h
    obtain ⟨p, hp, hup⟩ := h
    have hu (x : Fin 2 × Fin 2) : u ≠ Pi.single j x := fun he ↦ hup (by simp [he, hp])
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [pairCoeff, hp, hup])]
    simp [hu]

variable (n m : ℕ) [NeZero n] [NeZero m]

private def parentPairs (w : ZMod m → Fin 2) (p : ZMod n) : Fin 2 × Fin 2 :=
  (w (2 * (p.val : ZMod m)), w (2 * (p.val : ZMod m) + 1))

private noncomputable def circuit (hm : m = 2 * n) : BinCircuit n m hm (word n) (word m) 0 0 where
  pair _ := pairCoeff (stdAddChar (-1 : ZMod m))
  hasSum_pair _ a a' := by
    convert hasSum_pairCoeff (ZMod.norm_stdAddChar (-1 : ZMod m)) a a'
  pairOp := (Matrix.toEuclideanLin (Matrix.of fun w' w ↦
    ∏ p, pairCoeff (stdAddChar (-1 : ZMod m)) (w p) (parentPairs n m w' p))).toContinuousLinearMap
  inner_pairOp w w' := by
    simp [EuclideanSpace.inner_single_left, parentPairs]
  layers := []
  length_layers_le := le_rfl
  pairwise_disjoint := by simp

variable {n m}

private theorem inner_circuit_op (hm : m = 2 * n) (w : ZMod n → Fin 2) (w' : ZMod m → Fin 2) :
    ⟪word m w', (circuit n m hm).op (word n w)⟫_ℂ =
      ∏ p, pairCoeff (stdAddChar (-1 : ZMod m)) (w p) (parentPairs n m w' p) := by
  have h : (circuit n m hm).op = (circuit n m hm).pairOp := by
    ext1 x
    simp [BinCircuit.op, circuit]
  rw [h]
  exact (circuit n m hm).inner_pairOp w w'

private theorem parentPairs_injective (hm : m = 2 * n) : Function.Injective (parentPairs n m) := by
  subst hm
  intro w w' h
  funext j
  obtain ⟨⟨p, e⟩, rfl⟩ := (binChildren_bijective n).surjective j
  have hp := Prod.ext_iff.mp (congrFun h p)
  fin_cases e
  · simpa [parentPairs] using hp.1
  · simpa [parentPairs] using hp.2

private theorem parentPairs_single (hm : m = 2 * n) (j : ZMod n) :
    parentPairs n m (Pi.single (2 * (j.val : ZMod m)) 1) = Pi.single j (1, 0) ∧
      parentPairs n m (Pi.single (2 * (j.val : ZMod m) + 1) 1) = Pi.single j (0, 1) := by
  subst hm
  have h (p : ZMod n) (e e' : Fin 2) :
      2 * (p.val : ZMod (2 * n)) + (e.val : ZMod (2 * n)) = 2 * (j.val : ZMod (2 * n)) + e'.val ↔
        p = j ∧ e = e' :=
    ((binChildren_bijective n).injective.eq_iff (a := (p, e)) (b := (j, e'))).trans Prod.ext_iff
  have h₀₀ (p : ZMod n) := h p 0 0
  have h₀₁ (p : ZMod n) := h p 0 1
  have h₁₀ (p : ZMod n) := h p 1 0
  have h₁₁ (p : ZMod n) := h p 1 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at h₀₀ h₀₁ h₁₀ h₁₁
  constructor <;> funext p <;>
    simp only [parentPairs, Pi.single_apply, h₀₀, h₀₁, h₁₀, h₁₁] <;>
    by_cases hp : p = j <;> simp [hp]

private theorem circuit_word_zero (hm : m = 2 * n) :
    (circuit n m hm).op (word n 0) = word m 0 := by
  apply (word m).repr.injective
  ext w'
  rw [(word m).repr_apply_apply, (word m).repr_apply_apply, inner_circuit_op,
    prod_pairCoeff_zero, inner_word]
  exact if_congr ((parentPairs_injective hm).eq_iff' (b := 0) rfl) rfl rfl

private theorem circuit_flip (hm : m = 2 * n) (j : ZMod n) :
    (circuit n m hm).op (flip n j) = ((√2 : ℝ) : ℂ)⁻¹ •
      (flip m (2 * (j.val : ZMod m)) +
        stdAddChar (-1 : ZMod m) • flip m (2 * (j.val : ZMod m) + 1)) := by
  apply (word m).repr.injective
  ext w'
  rw [(word m).repr_apply_apply, (word m).repr_apply_apply, flip, inner_circuit_op,
    prod_pairCoeff_single, ← (parentPairs_single hm j).1, ← (parentPairs_single hm j).2]
  simp only [(parentPairs_injective hm).eq_iff, inner_smul_right, inner_add_right, flip, inner_word]

private theorem circuit_wave (hm : m = 2 * n) : (circuit n m hm).op (wave n) = wave m := by
  have hchar (j : ZMod n) :
      stdAddChar (-(2 * (j.val : ZMod m))) = stdAddChar (-j) := by
    subst hm
    have h := ZMod.stdAddChar_two_mul_intCast (N := n) (-(j.val : ℤ))
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    rw [← h]
    ring_nf
  have hs : ((√m : ℝ) : ℂ)⁻¹ = ((√n : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, Complex.ofReal_mul, mul_inv,
      mul_comm]
  have hsum : ∑ j : ZMod m, stdAddChar (-j) • flip m j =
      ∑ j : ZMod n, stdAddChar (-j) • (flip m (2 * (j.val : ZMod m)) +
        stdAddChar (-1 : ZMod m) • flip m (2 * (j.val : ZMod m) + 1)) := by
    subst hm
    rw [← (Equiv.ofBijective _ (binChildren_bijective n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.sum_univ_two, Equiv.ofBijective_apply, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, neg_add, AddChar.map_add_eq_mul, hchar, smul_add, smul_smul,
      neg_zero, AddChar.map_zero_eq_one, mul_one, add_zero]
  rw [wave, wave, hsum, hs, mul_smul, map_smul, map_sum, Finset.smul_sum (r := ((√2 : ℝ) : ℂ)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, circuit_flip, smul_comm]

private theorem circuit_comp_code (hm : m = 2 * n) :
    (circuit n m hm).op ∘L code n = code m := by
  refine two_ext ?_ ?_
  · rw [comp_apply, code_zero, code_zero, circuit_word_zero]
  · rw [comp_apply, code_one, code_one, circuit_wave]

end Circuit

/-! ### Lifts of local observables -/

section Lift

variable (n : ℕ) [NeZero n]

private noncomputable def lift (a : Two →L[ℂ] Two) : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  ⟪lev 0, a (lev 0)⟫_ℂ • 1

private theorem norm_lift_le (a : Two →L[ℂ] Two) : ‖lift n a‖ ≤ ‖a‖ := by
  have h : ‖⟪lev 0, a (lev 0)⟫_ℂ‖ ≤ ‖a‖ := by
    simpa [lev.norm_eq_one] using (norm_inner_le_norm (lev 0) (a (lev 0))).trans
      (mul_le_mul_of_nonneg_left (a.le_opNorm (lev 0)) (norm_nonneg _))
  exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ContinuousLinearMap.norm_id_le).trans h)

private theorem adjoint_lift (a : Two →L[ℂ] Two) : (lift n a)† = lift n (star a) := by
  rw [lift, lift, ← star_eq_adjoint, star_smul, star_one, star_eq_adjoint a, adjoint_inner_right,
    ← inner_conj_symm (a (lev 0))]
  rfl

private theorem lift_comp_code {a : Two →L[ℂ] Two} (ha : a ∈ scalars) :
    lift n a ∘L code n = code n ∘L a := by
  conv_rhs =>
    rw [eq_inner_smul_one_of_forall_commute (commute_of_mem_scalars ha) (lev.norm_eq_one 0)]
  ext1 x
  simp [lift]

end Lift

section Stages

local instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩

private theorem two_pow_succ' (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k

private theorem eventually_lift_supported (J : ProperArc) (a : Two →L[ℂ] Two) :
    ∀ᶠ k in atTop, ∃ (j : ZMod (2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 2 ^ k),
      (cellArc (2 ^ k) r j hr hrn).CompactlyInside J ∧
        IsBinSupportedOn (word (2 ^ k)) (cyclicArc (2 ^ k) r j : Set (ZMod (2 ^ k)))
          (lift (2 ^ k) a) := by
  filter_upwards [exists_cellArc_compactlyInside J
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))] with k hk
  obtain ⟨j, r, hr, hrn, hJ⟩ := hk
  exact ⟨j, r, hr, hrn, hJ, IsBinSupportedOn.scalar _⟩

/-- The plane-wave code of the two-level net. -/
private noncomputable def planeWaveCode : CyclicVectorCode twoNet rot where
  n k := 2 ^ k
  n_succ := two_pow_succ'
  β _ := Fin 2
  countable _ := inferInstance
  𝒟 k := SpinWords (2 ^ k) 2
  basis k := word (2 ^ k)
  shift k := binShift (2 ^ k)
  isBinShift k := isBinShift_binShift (2 ^ k)
  code k := code (2 ^ k)
  adjoint_comp_code k := code_adjoint_comp (2 ^ k)
  shift_comp_code k := binShift_comp_code (2 ^ k)
  depth := 0
  width := 0
  circuit k := circuit (2 ^ k) (2 ^ (k + 1)) (two_pow_succ' k)
  summable := by simp only [circuit_comp_code, sub_self, norm_zero, summable_zero]
  lift _ _ _ a k := lift (2 ^ k) a
  eventually_isBinSupportedOn _ J _ a := eventually_lift_supported J a
  norm_lift_le _ _ _ a k := norm_lift_le (2 ^ k) a
  adjoint_lift _ _ _ a k := adjoint_lift (2 ^ k) a
  tendsto_lift _ _ _ a := by
    simp only [lift_comp_code _ a.2, sub_self, norm_zero, tendsto_const_nhds]

/-- The energy off the code. -/
private noncomputable def penalty (n : ℕ) : ℝ := (3 + 2 * n) ^ 2

private theorem one_le_penalty (n : ℕ) : 1 ≤ penalty n :=
  one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The spin energy: `0` on the vacuum, `1` on the wave and the penalty off the code. -/
private noncomputable def energy (n : ℕ) [NeZero n] : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  code n ∘L diag (0 : ℝ) (1 : ℝ) ∘L (code n)† + (penalty n : ℂ) • (1 - code n ∘L (code n)†)

private theorem exp_smul_energy (n : ℕ) [NeZero n] (z : ℂ) :
    exp (z • energy n) = code n ∘L diag 1 (Complex.exp z) ∘L (code n)† +
      Complex.exp (z * penalty n) • (1 - code n ∘L (code n)†) := by
  rw [energy, exp_smul_isometry_block (code_adjoint_comp n), exp_smul_diag,
    Complex.exp_eq_exp_ℂ]
  simp

private theorem tendsto_two_pow_mul_exp_penalty {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ 2 ^ k * Real.exp (-(t * penalty (2 ^ k)))) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero two_pos ht fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact pow_le_pow_left₀ hn (by linarith) 2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))

/-- The finite spin tower of the plane-wave code. -/
private noncomputable def planeWaveTower : FiniteSpinTower twoNet rot heat where
  n k := 2 ^ k
  n_succ := two_pow_succ'
  d _ := 2
  d_pos _ := two_pos
  P _ := 1
  isStarProjection _ := IsStarProjection.one _
  P_succ_comp _ := rfl
  tendsto_P _ := tendsto_const_nhds
  P_vacuum _ := rfl
  T k := code (2 ^ k)
  adjoint_comp_T k := code_adjoint_comp (2 ^ k)
  shift k := binShift (2 ^ k)
  isBinShift k := isBinShift_binShift (2 ^ k)
  shift_comp_T k := binShift_comp_code (2 ^ k)
  K k := energy (2 ^ k)
  c k := penalty (2 ^ k)
  K_nonneg k := isometry_block_nonneg (code_adjoint_comp _) (diag_nonneg le_rfl zero_le_one)
    (zero_le_one.trans (one_le_penalty _))
  K_le k := isometry_block_le
    (diag_le_smul_one (zero_le_one.trans (one_le_penalty _)) (one_le_penalty _))
  shift_comp_K k := comp_isometry_block_comm (binShift_mem_unitary _) (rot (1 / (2 ^ k : ℕ))).2
    (binShift_comp_code _) (diag_commute _ _ _ _) _
  exp_neg_K k t _ := by
    rw [exp_smul_energy, heat_rpow]
    push_cast
    rw [neg_mul]
  exp_K_comp_T k t := by
    have h (x : Two) : ((code (2 ^ k))†) (code (2 ^ k) x) = x :=
      DFunLike.congr_fun (code_adjoint_comp (2 ^ k)) x
    rw [exp_smul_energy, stripUnitary_heat]
    ext1 x
    simp [h]
  tendsto_complement t ht := by exact_mod_cast tendsto_two_pow_mul_exp_penalty ht
  depth := 0
  width := 0
  circuit k := circuit (2 ^ k) (2 ^ (k + 1)) (two_pow_succ' k)
  summable := by
    have h (k : ℕ) : (circuit (2 ^ k) (2 ^ (k + 1)) (two_pow_succ' k)).op ∘L code (2 ^ k) -
        code (2 ^ (k + 1)) ∘L 1 = 0 := by
      rw [circuit_comp_code]
      exact sub_self _
    simp only [h, norm_zero, summable_zero]
  lift _ _ _ a k := lift (2 ^ k) a
  eventually_isBinSupportedOn _ J _ a := eventually_lift_supported J a
  norm_lift_le _ _ _ a k := norm_lift_le (2 ^ k) a
  adjoint_lift _ _ _ a k := adjoint_lift (2 ^ k) a
  tendsto_lift _ _ _ a ξ := by
    simp only [← comp_apply, lift_comp_code _ a.2, sub_self, norm_zero, tendsto_const_nhds]

end Stages

/-- Cyclic vector codes (`db: cyclic-vector-code`) and finite spin towers exist over a net whose
rotation and time evolution are both non-scalar. The example has two levels, scalar local algebras
and plane waves as codes. `db: finite-spin-tower` -/
theorem exists_finiteSpinTower_nontrivial :
    ∃ (A : CircleNet (EuclideanSpace ℂ (Fin 2)))
      (R : ℝ → unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      A.IsRotationCovariant R ∧ NetDynamics A.vacuum R X ∧
      (∃ x, ∀ z : ℂ, (R x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ z • 1) ∧
      (∃ t, ∀ z : ℂ, stripUnitary X t ≠ z • 1) ∧
      Nonempty (CyclicVectorCode A R) ∧
      Nonempty (FiniteSpinTower A R X) := by
  have h : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨twoNet, rot, heat, rot_covariant, heat_dynamics, ⟨1 / 2, ?_⟩, ⟨Real.pi, ?_⟩,
    ⟨planeWaveCode⟩, ⟨planeWaveTower⟩⟩
  · have hp : phase (1 / 2) = -1 := by
      rw [phase, ← Complex.exp_pi_mul_I]
      push_cast
      ring_nf
    change ∀ z : ℂ, diag 1 (phase (1 / 2)) ≠ z • 1
    rw [hp]
    exact diag_ne_smul_one h
  · rw [stripUnitary_heat, Complex.exp_pi_mul_I]
    exact diag_ne_smul_one h

/-! ### The constant diagonal net and its code of constant words -/

section Diagonal

private theorem coe_centralizer_diag :
    Set.centralizer {T : Two →L[ℂ] Two | ∃ a b, T = diag a b} = {T | ∃ a b, T = diag a b} := by
  ext T
  refine ⟨fun h ↦ ⟨⟪lev 0, T (lev 0)⟫_ℂ, ⟪lev 1, T (lev 1)⟫_ℂ, ?_⟩, ?_⟩
  · have hc := h (diag 1 0) ⟨1, 0, rfl⟩
    have hd (v : Two) : diag 1 0 v = ⟪lev 0, v⟫_ℂ • lev 0 := by
      conv_lhs => rw [← lev.sum_repr' v, Fin.sum_univ_two, map_add, map_smul, map_smul, diag_zero,
        diag_one, one_smul, zero_smul, smul_zero, add_zero]
    have h₀ : diag 1 0 (T (lev 0)) = T (diag 1 0 (lev 0)) := DFunLike.congr_fun hc (lev 0)
    have h₁ : diag 1 0 (T (lev 1)) = T (diag 1 0 (lev 1)) := DFunLike.congr_fun hc (lev 1)
    rw [hd, diag_zero, one_smul] at h₀
    rw [hd, diag_one, zero_smul, T.map_zero] at h₁
    refine two_ext ?_ ?_
    · rw [diag_zero, h₀]
    · rw [diag_one]
      conv_lhs => rw [← lev.sum_repr' (T (lev 1)), Fin.sum_univ_two, h₁, zero_add]
  · rintro ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact diag_commute _ _ _ _

private noncomputable def diagonals : VonNeumannAlgebra Two where
  carrier := {T | ∃ a b, T = diag a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, diag_mul _ _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, two_ext
      (by rw [add_apply, diag_zero, diag_zero, diag_zero, add_smul])
      (by rw [add_apply, diag_one, diag_one, diag_one, add_smul])⟩
  algebraMap_mem' z := ⟨z, z, two_ext
    (by rw [Algebra.algebraMap_eq_smul_one, diag_zero, smul_apply, one_apply_eq_self])
    (by rw [Algebra.algebraMap_eq_smul_one, diag_one, smul_apply, one_apply_eq_self])⟩
  star_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, star_diag _ _⟩
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer {T : Two →L[ℂ] Two | ∃ a b, T = diag a b}) = _
    rw [coe_centralizer_diag, coe_centralizer_diag]

private theorem centralizer_diagonals :
    Set.centralizer (diagonals : Set (Two →L[ℂ] Two)) = diagonals := coe_centralizer_diag

private noncomputable def diagonalNet : CircleNet Two where
  algebras := ⟨fun _ ↦ diagonals, fun _ _ _ ↦ le_rfl⟩
  locality _ := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact diag_commute _ _ _ _
  vacuum := lev 0
  vacuum_norm := lev.norm_eq_one 0

private theorem diagonalNet_covariant : diagonalNet.IsRotationCovariant fun _ ↦ 1 where
  map_zero := rfl
  map_add _ _ := (one_mul _).symm
  map_one := rfl
  continuous _ := continuous_const
  vacuum _ := rfl
  covariant x I := by
    change _ '' (diagonals : Set (Two →L[ℂ] Two)) = (diagonals : Set (Two →L[ℂ] Two))
    simp

private theorem diagonalNet_haagDual : diagonalNet.IsHaagDual := fun _ ↦
  SetLike.coe_injective (by
    rw [VonNeumannAlgebra.coe_commutant]
    exact centralizer_diagonals.symm)

variable (n : ℕ) [NeZero n]

private noncomputable def constCode : Two →L[ℂ] SpinWords n 2 :=
  (lev.toBasis.constr ℂ fun i ↦ word n fun _ ↦ i).toContinuousLinearMap

private theorem constCode_lev (i : Fin 2) : constCode n (lev i) = word n fun _ ↦ i := by
  have h := lev.toBasis.constr_basis ℂ (fun i ↦ word n fun _ ↦ i) i
  rwa [lev.coe_toBasis] at h

private theorem constCode_adjoint_comp : (constCode n)† ∘L constCode n = 1 := by
  refine lev.continuousLinearMap_ext fun i ↦
    InnerProductSpace.ext_inner_left_basis lev.toBasis fun j ↦ ?_
  rw [lev.coe_toBasis, comp_apply, adjoint_inner_right, constCode_lev, constCode_lev, inner_word,
    one_apply_eq_self, orthonormal_iff_ite.mp lev.orthonormal]
  exact if_congr (Function.const_injective.eq_iff (a := j) (b := i)) rfl rfl

/-- The circuit that doubles every letter. -/
private noncomputable def doubling (m : ℕ) [NeZero m] (hm : m = 2 * n) :
    BinCircuit n m hm (word n) (word m) 0 0 where
  pair _ a x := if x = (a, a) then 1 else 0
  hasSum_pair _ a a' := by
    convert hasSum_fintype fun x : Fin 2 × Fin 2 ↦
      starRingEnd ℂ (if x = (a, a) then 1 else 0) * if x = (a', a') then 1 else 0
    fin_cases a <;> fin_cases a' <;> simp
  pairOp := (Matrix.toEuclideanLin (Matrix.of fun w' w ↦
    ∏ p, if parentPairs n m w' p = (w p, w p) then (1 : ℂ) else 0)).toContinuousLinearMap
  inner_pairOp w w' := by simp [EuclideanSpace.inner_single_left, parentPairs]
  layers := []
  length_layers_le := le_rfl
  pairwise_disjoint := by simp

private theorem doubling_comp_constCode (m : ℕ) [NeZero m] (hm : m = 2 * n) :
    (doubling n m hm).op ∘L constCode n = constCode m := by
  have h : (doubling n m hm).op = (doubling n m hm).pairOp := by
    ext1 x
    simp [BinCircuit.op, doubling]
  refine lev.continuousLinearMap_ext fun i ↦ (word m).repr.injective ?_
  ext w'
  rw [comp_apply, constCode_lev, constCode_lev, (word m).repr_apply_apply,
    (word m).repr_apply_apply, h, (doubling n m hm).inner_pairOp, inner_word]
  change ∏ p, (if parentPairs n m w' p = (i, i) then (1 : ℂ) else 0) = _
  have hp : (∀ p ∈ Finset.univ, parentPairs n m w' p = (i, i)) ↔ w' = fun _ ↦ i := by
    rw [← (parentPairs_injective hm).eq_iff, funext_iff]
    exact ⟨fun h p ↦ h p (Finset.mem_univ p), fun h p _ ↦ h p⟩
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, hp]

/-- A diagonal matrix as an operator on the letter of the bin `j`. -/
private noncomputable def siteLift (j : ZMod n) (a : Two →L[ℂ] Two) :
    SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  (EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).diagonalCLM fun w ↦ ⟪lev (w j), a (lev (w j))⟫_ℂ

private theorem siteLift_word (j : ZMod n) (a : Two →L[ℂ] Two) (w : ZMod n → Fin 2) :
    siteLift n j a (word n w) = ⟪lev (w j), a (lev (w j))⟫_ℂ • word n w := by
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  exact OrthonormalBasis.diagonalCLM_apply_basis _ _ w

private theorem siteLift_supported (j : ZMod n) (a : Two →L[ℂ] Two) {A : Set (ZMod n)}
    (hj : j ∈ A) : IsBinSupportedOn (word n) A (siteLift n j a) := by
  classical
  refine ⟨fun u v ↦ if u = v then ⟪lev (v ⟨j, hj⟩), a (lev (v ⟨j, hj⟩))⟫_ℂ else 0, fun w w' ↦ ?_⟩
  rw [siteLift_word, inner_smul_right, inner_word, mul_ite, mul_one, mul_zero]
  by_cases h : ∀ i ∉ A, w i = w' i
  · rw [ite_eq_left h]
    refine if_congr ⟨fun e ↦ by rw [e], fun e ↦ funext fun i ↦ ?_⟩ rfl rfl
    exact if hi : i ∈ A then congrFun e ⟨i, hi⟩ else h i hi
  · rw [ite_eq_right h, ite_eq_right fun e ↦ h fun i _ ↦ congrFun e i]

private theorem norm_siteLift_le (j : ZMod n) (a : Two →L[ℂ] Two) : ‖siteLift n j a‖ ≤ ‖a‖ := by
  refine OrthonormalBasis.opNorm_le_of_diagonal _
    (OrthonormalBasis.diagonalCLM_apply_basis _ _) (norm_nonneg a) fun w ↦ ?_
  simpa [lev.norm_eq_one] using (norm_inner_le_norm (lev (w j)) (a (lev (w j)))).trans
    (mul_le_mul_of_nonneg_left (a.le_opNorm (lev (w j))) (norm_nonneg _))

private theorem adjoint_siteLift (j : ZMod n) (a : Two →L[ℂ] Two) :
    (siteLift n j a)† = siteLift n j (star a) := by
  rw [siteLift, siteLift, ← star_eq_adjoint, OrthonormalBasis.star_diagonalCLM]
  congr 1
  funext w
  rw [Pi.star_apply, star_eq_adjoint a, adjoint_inner_right, ← inner_conj_symm (a _)]
  rfl

private theorem siteLift_comp_constCode (j : ZMod n) {a : Two →L[ℂ] Two} (ha : a ∈ diagonals) :
    siteLift n j a ∘L constCode n = constCode n ∘L a := by
  obtain ⟨c, d, rfl⟩ := ha
  have h (i : Fin 2) : ⟪lev i, lev i⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K]
  refine two_ext ?_ ?_ <;>
    simp only [comp_apply, constCode_lev, siteLift_word, diag_zero, diag_one, map_smul,
      inner_smul_right, h, mul_one]

local instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩

open scoped Classical in
/-- The bin that carries the lift to the collar `J`. -/
private noncomputable def site (J : ProperArc) (k : ℕ) : ZMod (2 ^ k) :=
  if h : ∃ (j : ZMod (2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 2 ^ k),
    (cellArc (2 ^ k) r j hr hrn).CompactlyInside J then h.choose else 0

/-- The code of constant words of the constant diagonal net. -/
private noncomputable def constantCode : CyclicVectorCode diagonalNet fun _ ↦ 1 where
  n k := 2 ^ k
  n_succ k := pow_succ' 2 k
  β _ := Fin 2
  countable _ := inferInstance
  𝒟 k := SpinWords (2 ^ k) 2
  basis k := word (2 ^ k)
  shift k := binShift (2 ^ k)
  isBinShift k := isBinShift_binShift (2 ^ k)
  code k := constCode (2 ^ k)
  adjoint_comp_code k := constCode_adjoint_comp (2 ^ k)
  shift_comp_code k := lev.continuousLinearMap_ext fun i ↦ by
    simp only [comp_apply, constCode_lev, isBinShift_binShift (2 ^ k) _, OneMemClass.coe_one,
      one_apply_eq_self]
  depth := 0
  width := 0
  circuit k := doubling (2 ^ k) (2 ^ (k + 1)) (pow_succ' 2 k)
  summable := by simp only [doubling_comp_constCode, sub_self, norm_zero, summable_zero]
  lift _ J _ a k := siteLift (2 ^ k) (site J k) a
  eventually_isBinSupportedOn _ J _ a := by
    filter_upwards [exists_cellArc_compactlyInside J
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))] with k hk
    obtain ⟨r, hr, hrn, hJ⟩ := hk.choose_spec
    refine ⟨hk.choose, r, hr, hrn, hJ, siteLift_supported _ _ _ ?_⟩
    rw [site, dite_eq_left hk]
    exact mem_cyclicArc.mpr ⟨0, hr, by simp⟩
  norm_lift_le _ J _ a k := norm_siteLift_le (2 ^ k) (site J k) a
  adjoint_lift _ J _ a k := adjoint_siteLift (2 ^ k) (site J k) a
  tendsto_lift _ _ _ a := by
    simp only [siteLift_comp_constCode _ _ a.2, sub_self, norm_zero, tendsto_const_nhds]

end Diagonal

/-- Cyclic vector codes exist over a net whose local algebras are not scalar, and all hypotheses on
the net in `uniformInverse_of_code` hold for it. The net is constant: every arc has the algebra of
diagonal matrices on `ℂ²`, the rotations are trivial, and the codes are the constant words. The net
is reducible, and it is not a conformal field theory. The refinement circuits have no gates, so the
example says nothing about the gates. `db: cyclic-vector-code` -/
theorem exists_cyclicVectorCode_nonscalar :
    ∃ (A : CircleNet (EuclideanSpace ℂ (Fin 2)))
      (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      A.IsRotationCovariant (fun _ ↦ 1) ∧ NetDynamics A.vacuum (fun _ ↦ 1) X ∧
      A.IsHaagDual ∧ A.IsInnerContinuous ∧ ¬ A.IsIrreducible ∧
      (∀ I, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) ∧
      Nonempty (CyclicVectorCode A fun _ ↦ 1) := by
  have h : (1 : ℂ) ≠ 0 := one_ne_zero
  refine ⟨diagonalNet, heat, diagonalNet_covariant,
    { heat_dynamics with rotation_comp := fun _ ↦ rfl }, diagonalNet_haagDual, fun I ↦ ?_,
    fun hi ↦ ?_, fun _ ↦ ⟨diag 1 0, ⟨1, 0, rfl⟩, diag_ne_smul_one h⟩, ⟨constantCode⟩⟩
  · obtain ⟨k, j, r, hr, hrn, hJ⟩ := (exists_cellArc_compactlyInside I
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))).exists
    have hU : (⋃ (J : ProperArc) (_ : J.CompactlyInside I),
        (diagonalNet.algebras J : Set (Two →L[ℂ] Two))) = diagonals :=
      Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl)
        (Set.subset_iUnion₂_of_subset _ hJ Set.Subset.rfl)
    rw [hU, centralizer_diagonals, centralizer_diagonals]
    rfl
  · obtain ⟨z, hz⟩ := hi (a := diag 1 0) (Set.mem_centralizer_iff.mpr fun T hT ↦ by
      obtain ⟨I, c, d, rfl⟩ := Set.mem_iUnion.mp hT
      exact diag_commute _ _ _ _)
    exact diag_ne_smul_one h z hz.symm

end CftAnyons
