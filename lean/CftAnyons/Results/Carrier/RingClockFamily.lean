/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.RingClockFamily.Member
public import CftAnyons.Results.Carrier.SparseProgram
public import CftAnyons.Results.Carrier.SparseWordLimit

/-!
# The clock Hamiltonian as a natural family bounded below

The clock Hamiltonian acts on the words of letters of every ring by one matrix (`Code`), so a lower
bound on words is one at every puncture (`Lower`), and the Hamiltonians at all punctures come from
one natural family (`Member`). For the program of a spin Hamiltonian `K ≥ -c₀` the bound on words is
`-(c₀ + ε)` for all large sizes. Hence the heat operators of the family have norm at most
`e^(t (c₀ + ε))`.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CftAnyons.UnitChart

open ContinuousLinearMap

section Spin

variable {n R d : ℕ} [NeZero n] {c₀ : ℝ} {K : SpinWords n d →L[ℂ] SpinWords n d}

private theorem neg_mul_norm_sq_le (hc : -c₀ • 1 ≤ K) (x : SpinWords n d) :
    -c₀ * ‖x‖ ^ 2 ≤ (⟪x, K x⟫_ℂ).re := by
  have h := (ContinuousLinearMap.le_def.1 hc).re_inner_nonneg_right x
  have h₁ : ⟪x, (K - -c₀ • 1) x⟫_ℂ = ⟪x, K x⟫_ℂ - ((-c₀ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x, K x - (-c₀) • x⟫_ℂ = _
    rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h₁, RCLike.re_eq_complex_re, Complex.sub_re, Complex.ofReal_re] at h
  linarith

/-- The lower bound of `K` is at least `-‖K‖`. There is a spin word since `d ≥ 1`. -/
private theorem neg_lt_of_norm_lt [NeZero d] {N : ℝ} (hc : -c₀ • 1 ≤ K) (hK : ‖K‖ < N) :
    -c₀ < N := by
  classical
  let x : SpinWords n d := EuclideanSpace.single (fun _ ↦ 0) 1
  have hx : ‖x‖ = 1 := by simp [x]
  have h₁ := neg_mul_norm_sq_le hc x
  have h₂ : (⟪x, K x⟫_ℂ).re ≤ ‖x‖ * (‖K‖ * ‖x‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (K.le_opNorm x) (norm_nonneg _)))
  rw [hx] at h₁ h₂
  linarith

/-- On the sparse code the program operator keeps a lower bound of `K` of either sign. Off the code
it vanishes, so that a positive bound is lost there. -/
private theorem neg_mul_norm_sq_le_programOnData (hR : 0 < R) (hc : -c₀ • 1 ≤ K)
    (hN : -c₀ < (n * R : ℕ)) {y : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))}
    (hy : y ∈ sparsePrefixSpace n R (Fin d) (n * R)) :
    -c₀ * ‖y‖ ^ 2 ≤ (⟪y, programOnData hR K y⟫_ℂ).re := by
  let E := sparseInsert n R d ⟨0, hR⟩
  let X := sparsePrefixSpace n R (Fin d) (n * R)
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
  have hE : adjoint E ∘L E = 1 := (sparseInsert_isometry ⟨0, hR⟩).1
  have hQ : programOnData hR K y =
      E (K (adjoint E y)) + ((n * R : ℕ) : ℝ) • (y - E (adjoint E y)) := by
    have hP : (X.orthogonalProjectionOnto y :
        EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))) = y :=
      X.starProjection_eq_self_iff.2 hy
    change E (K (adjoint E y)) + ((n * R : ℕ) : ℝ) •
      ((X.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))) -
        E (adjoint E y)) = _
    rw [hP]
  have hEn : ‖E‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have h : ‖E x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        hE, one_apply_eq_self, inner_self_eq_norm_sq]
    rw [one_mul]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).le
  have hle : ‖adjoint E y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (((adjoint E).le_opNorm y).trans ?_) 2
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hEn
  have hin : (⟪y, programOnData hR K y⟫_ℂ).re = (⟪adjoint E y, K (adjoint E y)⟫_ℂ).re +
      (n * R : ℕ) * (‖y‖ ^ 2 - ‖adjoint E y‖ ^ 2) := by
    rw [hQ, inner_add_right, ← Complex.coe_smul, inner_smul_right, inner_sub_right,
      ← adjoint_inner_left, ← adjoint_inner_left E, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hin]
  nlinarith [neg_mul_norm_sq_le hc (adjoint E y)]

end Spin

/-- The bound on words: near `-c₀` on the range of the band isometry, and far above it on the
complement, which is invariant because the Hamiltonian is self-adjoint. -/
private theorem neg_mul_norm_sq_le_of_band {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (W : E →ₗᵢ[ℂ] F) {l : ℝ}
    (hr : ∀ x, H (W x) ∈ LinearMap.range W.toLinearMap)
    (h₁ : ∀ x, l * ‖x‖ ^ 2 ≤ (⟪W x, H (W x)⟫_ℂ).re)
    (h₂ : ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, l * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) (v : F) :
    l * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re := by
  let L := LinearMap.range W.toLinearMap
  obtain ⟨y, ⟨x, rfl⟩, v', hv', rfl⟩ := L.exists_add_mem_mem_orthogonal v
  change l * ‖W x + v'‖ ^ 2 ≤ (⟪W x + v', H (W x + v')⟫_ℂ).re
  have h₃ : ⟪v', H (W x)⟫_ℂ = 0 := L.inner_left_of_mem_orthogonal (hr x) hv'
  have h₄ : ⟪W x, H v'⟫_ℂ = 0 := by
    rw [← hH.adjoint_eq, adjoint_inner_right]
    exact L.inner_right_of_mem_orthogonal (hr x) hv'
  have h₅ : ‖W x + v'‖ ^ 2 = ‖x‖ ^ 2 + ‖v'‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (W x) v'
    have h₀ : ⟪W x, v'⟫_ℂ = 0 := L.inner_right_of_mem_orthogonal ⟨x, rfl⟩ hv'
    rw [h₀, W.norm_map] at h
    simpa using h
  rw [h₅, map_add, inner_add_left, inner_add_right, inner_add_right, h₃, h₄]
  simp only [add_zero, zero_add, Complex.add_re]
  linarith [h₁ x, h₂ v' hv']

end CftAnyons.UnitChart

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

/-- For a spin Hamiltonian `K ≥ -c₀` and all sizes above a number that depends only on `ε`, the heat
operators of the natural family of the clock Hamiltonian have norm at most `e^(t (c₀ + ε))`.
`module: ring-clock-family.heat` -/
theorem exists_norm_exp_clockHamiltonian_family_le {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {c₀ ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) (_ : IsUnitCopies b)
      (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K) (_ : ‖K‖ < (n * R : ℕ))
      (_ : -c₀ • 1 ≤ K) (S : naturalFamilyAlgebra C Y (n * R * m)) (_ : IsSelfAdjoint S)
      (_ : letI := tensorPowExactPairing Y Y' m
        ∀ (p : Puncture C) (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)),
          block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p
              (f ≫ (blockPowerIso Y m (n * R)).hom) =
            (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h
              (programOnData (by omega) K) f ≫ (blockPowerIso Y m (n * R)).hom :
              RingSpace p.obj.obj p.dual Y (n * R * m))) (t : ℝ) (_ : 0 ≤ t),
      ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * (c₀ + ε)) := by
  obtain ⟨N₀, hN₀⟩ := exists_wordHamiltonian_band hε
  refine ⟨N₀, fun Y Y' _ _ m n R d _ _ hn hR h hN hd b hb K hK hKN hc S hS hblk t ht ↦ ?_⟩
  let := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  have hR₀ : 0 < R := by omega
  obtain ⟨hQ, -, -, -, hQN, -⟩ := programOnData_energy hR₀ hK
  have hcN : -c₀ < (n * R : ℕ) := neg_lt_of_norm_lt hc hKN
  have hN₂ : (2 : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast h
  -- both penalties are above the size
  have hpow (k : ℕ) : ((n * R : ℕ) : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ (k + 3) / 4 := by
    have h₁ : (1 : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ k := one_le_pow₀ (by linarith)
    have h₂ : (4 : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ 2 := by nlinarith
    have h₃ : (4 : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ k * ((n * R : ℕ) : ℝ) ^ 2 := by nlinarith
    rw [show ((n * R : ℕ) : ℝ) ^ (k + 3) =
      ((n * R : ℕ) : ℝ) ^ k * ((n * R : ℕ) : ℝ) ^ 2 * ((n * R : ℕ) : ℝ) by ring]
    nlinarith
  have hword (v : Words n R (Fin d)) :
      -(c₀ + ε) * ‖v‖ ^ 2 ≤ (⟪v, wordHamiltonian (programOnData hR₀ K) v⟫_ℂ).re := by
    obtain ⟨W, hW, -, hWK, hWc⟩ := hN₀ hn hR hN hd K hK hKN
    refine neg_mul_norm_sq_le_of_band (isSelfAdjoint_wordHamiltonian (dualPow Y' m) hb h hQ) W hW
      (fun x ↦ ?_) (fun x hx ↦ ?_) v
    · have h₁ := neg_mul_norm_sq_le_programOnData hR₀ hc hcN x.2
      have h₂ := (Complex.abs_re_le_norm _).trans (hWK x x)
      rw [Complex.sub_re] at h₂
      have h₃ := (abs_le.1 h₂).1
      rw [Submodule.norm_coe] at h₁
      nlinarith
    · refine le_trans ?_ (hWc x hx)
      exact mul_le_mul_of_nonneg_right (by linarith [hpow 33]) (sq_nonneg _)
  have hp (p : Puncture C) (x : RingSpace p.obj.obj p.dual Y (n * R * m)) :
      -(c₀ + ε) * ‖x‖ ^ 2 ≤ (⟪x, block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p x⟫_ℂ).re := by
    obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y m (n * R)
    obtain ⟨f, rfl⟩ := W.surjective x
    have hSW : block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p (W f) =
        W (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h
          (programOnData hR₀ K) f) :=
      (congrArg _ (hW f)).trans ((hblk p f).trans (hW _).symm)
    rw [hSW, W.inner_map_map, W.norm_map]
    have h₁ := min_mul_norm_sq_le_clockHamiltonian p.obj.obj p.obj.property p.dual (tensorPow Y m)
      (dualPow Y' m) hb h hQ (hQN hKN.le) hword f
    rwa [min_eq_left] at h₁
    rw [← pow_mul]
    have h₂ : (0 : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ (2 * 54) := by positivity
    linarith [hpow 105]
  exact (norm_exp_neg_smul_le S hS _ hp t ht).trans (by rw [mul_neg, neg_neg])

private theorem isUnitCopies_comp_rightUnitor_inv {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {Y : C}
    {ι : Type*} {b : ι → (𝟙_ C ⟶ Y)} (hb : IsUnitCopies b) :
    IsUnitCopies fun l ↦ b l ≫ (ρ_ Y).inv := by
  have key (l l') : (b l ≫ (ρ_ Y).inv) ≫ (b l' ≫ (ρ_ Y).inv)† = b l ≫ (b l')† := by
    simp [DaggerCategory.dagger_comp, DaggerCategory.dagger_rightUnitor_inv]
  exact ⟨fun l ↦ (key l l).trans (hb.1 l), fun l l' hl ↦ (key l l').trans (hb.2 l l' hl)⟩

-- In finite-dimensional Hilbert spaces, with two bins and two spin letters: `K` is the projection
-- onto one spin word, and there is a family with the bound, for a size that depends on `ε`.
example {ε : ℝ} (hε : 0 < ε) : ∃ (Y Y' : GradedHilb Unit) (_ : ExactPairing Y Y')
    (_ : IsStandard Y Y') (R : ℕ) (hR : 0 < R) (h : 2 ≤ 2 * R)
    (b : Letter 2 R (Fin 2) → (𝟙_ (GradedHilb Unit) ⟶ tensorPow Y 1))
    (K : SpinWords 2 2 →L[ℂ] SpinWords 2 2)
    (S : naturalFamilyAlgebra (GradedHilb Unit) Y (2 * R * 1)),
    IsUnitCopies b ∧ IsStarProjection K ∧ K ≠ 0 ∧ K ≠ 1 ∧ IsSelfAdjoint S ∧
      (letI := tensorPowExactPairing Y Y' 1
        ∀ (p : Puncture (GradedHilb Unit)) (f : RingSpace p.obj.obj p.dual (tensorPow Y 1) (2 * R)),
          block (S : PunctureSum (GradedHilb Unit) Y (2 * R * 1) →L[ℂ] _) p p
              (f ≫ (blockPowerIso Y 1 (2 * R)).hom) =
            (clockHamiltonian p.obj.obj p.dual (tensorPow Y 1) (dualPow Y' 1) b h
              (programOnData hR K) f ≫ (blockPowerIso Y 1 (2 * R)).hom :
              RingSpace p.obj.obj p.dual Y (2 * R * 1))) ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * (0 + ε)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_clockHamiltonian_family_le (C := GradedHilb Unit) (c₀ := 0) hε
  obtain ⟨Y, Y', hY, hY', b, hb⟩ := GradedHilb.exists_isUnitCopies (Letter 2 (N₀ + 2) (Fin 2))
  let b' (l : Letter 2 (N₀ + 2) (Fin 2)) : 𝟙_ (GradedHilb Unit) ⟶ tensorPow Y 1 :=
    b l ≫ (ρ_ Y).inv
  have hb' : IsUnitCopies b' := isUnitCopies_comp_rightUnitor_inv hb
  let x : SpinWords 2 2 := EuclideanSpace.single 0 1
  let y : SpinWords 2 2 := EuclideanSpace.single 1 1
  have hx : x ≠ 0 := by simp [x]
  have hy : y ≠ 0 := by simp [y]
  let K : SpinWords 2 2 →L[ℂ] SpinWords 2 2 := (ℂ ∙ x).starProjection
  have hK : IsStarProjection K := isStarProjection_starProjection
  have hKx : K x = x :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self x)
  have hKy : K y = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff (K := ℂ ∙ x)).2 ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h : (0 : ZMod 2 → Fin 2) ≠ 1 := by decide
    simp [x, y, EuclideanSpace.inner_single_left, h]
  have hN : 2 ≤ 2 * (N₀ + 2) := by omega
  obtain ⟨S, hS, hblk⟩ := exists_clockHamiltonian_family Y Y' hb' hN
    (programOnData_energy (show 0 < N₀ + 2 by omega) hK.isSelfAdjoint).1
  have hKn : ‖K‖ < (2 * (N₀ + 2) : ℕ) := by
    refine (Submodule.starProjection_norm_le _).trans_lt ?_
    exact_mod_cast (by omega : 1 < 2 * (N₀ + 2))
  refine ⟨Y, Y', hY, hY', N₀ + 2, by omega, hN, b', K, S, hb', hK, fun h ↦ hx ?_, fun h ↦ hy ?_, hS,
    hblk, fun t ht ↦ hN₀ Y Y' le_rfl (by omega) hN (by omega) (by omega) b' hb' K hK.isSelfAdjoint
      hKn (by simpa using hK.nonneg) S hS hblk t ht⟩
  · rw [← hKx, h, zero_apply]
  · rw [← hKy, h, one_apply_eq_self]

end CategoryTheory.Center
