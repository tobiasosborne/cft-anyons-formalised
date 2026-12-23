/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockChart.Pieces
public import CftAnyons.Results.Carrier.SectorClockChart.ProgramEdges

/-!
# The program on the path words

Module `sector-clock-chart`. The program is zero on every path word except the last branch word, and
there it is the operator of the trial on the data in their order on the ring.
-/

@[expose] public section

universe v u

noncomputable section

namespace CftAnyons

open scoped TensorProduct InnerProductSpace

/-- The cell before `j` is the one at the offset `N - 1` from `j`. -/
private theorem val_sub_add_one_eq_iff {N : ℕ} (t j : Fin N) :
    ((t - j : Fin N) : ℕ) + 1 = N ↔ finRotate N t = j := by
  have : NeZero N := j.neZero
  have ht : (t : ℕ) = (((t - j : Fin N) : ℕ) + j) % N := by rw [← Fin.val_add, sub_add_cancel]
  rw [Fin.ext_iff, val_finRotate, ht, Nat.mod_add_mod]
  have hr := (t - j).isLt
  have hj := j.isLt
  generalize ((t - j : Fin N) : ℕ) = r at hr
  generalize (j : ℕ) = i at hj
  rcases Nat.lt_or_ge (r + i + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A final head in a path word is the head of the last branch word, in the cell before the
mark. -/
private theorem clockPathWord_eq_final {Q : Type*} {N : ℕ} {q q' : Q} {j t : Fin N}
    {u : ClockStep N} {i : ℕ} {hi : 1 ≤ i} {hi' : i + 1 ≤ N} (hN : i + 1 = N)
    (h : clockPathWord q j u t = .G q' i hi hi') :
    (∃ k : Fin (N - 1), (k : ℕ) + 2 = N ∧ u = .branch k) ∧ finRotate N t = j := by
  cases u with
  | branch k =>
    simp only [clockPathWord] at h
    split_ifs at h with h₀ h₁ h₂
    injection h with _ hk
    exact ⟨⟨k, by omega, rfl⟩, (val_sub_add_one_eq_iff t j).1 (by omega)⟩
  | _ => simp only [clockPathWord] at h; split_ifs at h

section Code

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A vector of the code is the sum of its components on the basis words of the code. -/
private theorem sum_code_smul_single {y : EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hy : y ∈ sparsePrefixSpace n R V (n * R)) :
    ∑ b : Fin (n * R) → Option V,
      (if EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
        ⟪(EuclideanSpace.single b (1 : ℂ) : EuclideanSpace ℂ (Fin (n * R) → Option V)), y⟫_ℂ •
          EuclideanSpace.single b (1 : ℂ) else 0) = y := by
  have h0 (b : Fin (n * R) → Option V)
      (hb : EuclideanSpace.single b (1 : ℂ) ∉ sparsePrefixSpace n R V (n * R)) : y b = 0 := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have hx' : x ∈ sparsePrefixSpace n R V (n * R) := Submodule.subset_span hx
      obtain ⟨w, rfl, -⟩ := hx
      exact PiLp.single_eq_of_ne 2 (fun e ↦ hb (by rwa [e])) _
    | zero => rfl
    | add x x' _ _ hx hx' => exact (congrArg₂ (· + ·) hx hx').trans (add_zero 0)
    | smul c x _ hx => exact (congrArg (c * ·) hx).trans (mul_zero c)
  ext a
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · split_ifs with ha
    · simp
    · exact (h0 a ha).symm
  · intro b _ hb
    split_ifs
    · simp [hb.symm]
    · rfl
  · simp

open Classical in
/-- The same for the images of the basis words under a unitary that preserves the code. -/
private theorem sum_code_smul_map (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hA : ∀ y, A y ∈ sparsePrefixSpace n R V (n * R) ↔ y ∈ sparsePrefixSpace n R V (n * R))
    {y : EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hy : y ∈ sparsePrefixSpace n R V (n * R)) :
    ∑ b : Fin (n * R) → Option V,
      (if EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
        ⟪A (EuclideanSpace.single b (1 : ℂ)), y⟫_ℂ • A (EuclideanSpace.single b (1 : ℂ))
          else 0) = y := by
  obtain ⟨y, rfl⟩ := A.surjective y
  conv_rhs => rw [← sum_code_smul_single ((hA y).1 hy), map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rw [map_smul, A.inner_map_map]
  · rw [map_zero]

/-- A subspace that contains the products `m ⊗ A b`, `b` a basis word of the code, contains the
product with the code. -/
private theorem range_lTensor_code_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hA : ∀ y, A y ∈ sparsePrefixSpace n R V (n * R) ↔ y ∈ sparsePrefixSpace n R V (n * R))
    (P : Submodule ℂ (E ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V)))
    (hP : ∀ (m : E) (b : Fin (n * R) → Option V),
      EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
        m ⊗ₜ[ℂ] A (EuclideanSpace.single b 1) ∈ P) :
    ((sparsePrefixSpace n R V (n * R)).subtype.lTensor E).range ≤ P := by
  rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨m, y, rfl⟩, rfl⟩
  classical
  change m ⊗ₜ[ℂ] (y : EuclideanSpace ℂ (Fin (n * R) → Option V)) ∈ P
  rw [← sum_code_smul_map A hA y.2, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  split_ifs with hb
  · rw [TensorProduct.tmul_smul]
    exact P.smul_mem _ (hP m b hb)
  · rw [TensorProduct.tmul_zero]
    exact P.zero_mem

end Code

end CftAnyons

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

include hz hv

omit [IsStandard z.1 a'] in
/-- The program gate at a cell vanishes on the words that have no final head there. -/
private theorem arcOp_sectorProgramGate_eq_zero (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R))
    (w : Fin (n * R) → ClockLetter Q (n * R))
    (hw : ∀ q i hi hi', i + 1 = n * R → w t ≠ .G q i hi hi') {ψ : RingSpace z a' X (n * R)}
    (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (t : ℤ)
      (sectorProgramGate v h K t)) ψ = 0 := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨x, f, rfl⟩ := hψ
    exact arcOp_comp_objectWord_eq_zero z X X' hz _ _ t _
      (letter_comp_sectorProgramGate_eq_zero hv h K t ⟨w t, x t⟩ hw) f
  | zero => exact map_zero _
  | add ψ φ _ _ hψ hφ => rw [map_add, hψ, hφ, add_zero]
  | smul c ψ _ hψ => rw [map_smul, hψ, smul_zero]

omit [IsStandard z.1 a'] in
/-- The program vanishes on the path words without a final head. -/
theorem sectorProgram_eq_zero (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (q : Q) (j : Fin (n * R))
    (u : ClockStep (n * R)) (hu : ∀ k : Fin (n * R - 1), (k : ℕ) + 2 = n * R → u ≠ .branch k) :
    sectorProgram z a' X X' v h K (clockPathWord q j u) = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hgate : (∑ t : Fin (n * R), ringOp a' (arcOp z X X'
      (show 1 + (n * R - 1) = n * R by omega) (t : ℤ) (sectorProgramGate v h K t)))
        (x : RingSpace z a' X (n * R)) = 0 := by
    refine (sum_apply _ _ _).trans (Finset.sum_eq_zero fun t _ ↦ ?_)
    refine arcOp_sectorProgramGate_eq_zero z hz a' X X' hv h K t _ (fun q' i hi hi' hN e ↦ ?_) x.2
    obtain ⟨⟨k, hk, rfl⟩, -⟩ := clockPathWord_eq_final hN e
    exact hu k hk rfl
  exact (congrArg (wordSector z a' X v _).orthogonalProjectionOnto hgate).trans (map_zero _)

open Classical in
/-- The program on the last branch word, in coordinates that turn the sparse words to their order on
the ring. The words `ω b` are read from the mark. -/
theorem sectorProgram_final (_hn : 2 ≤ n) (_hR : 2 ≤ R) [Nonempty V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (q : Q)
    (hK : ∀ x ∈ sparsePrefixSpace n R V (n * R), K q x ∈ sparsePrefixSpace n R V (n * R))
    (j : Fin (n * R))
    (k : Fin (n * R - 1)) (hk : (k : ℕ) + 2 = n * R)
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hA : ∀ y ∈ sparsePrefixSpace n R V (n * R), A y = (wordShift (n * R) (Option V) ^ (j : ℕ)) y)
    (hA' : ∀ y, A y ∈ sparsePrefixSpace n R V (n * R) ↔ y ∈ sparsePrefixSpace n R V (n * R))
    (ω : (Fin (n * R) → Option V) → (T.mark q ⟶ tensorPow X (n * R)))
    (hω : ∀ (t : Fin (n * R)) (b : Fin (n * R) → Option V),
      EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) → ∀ m : z.1 ⟶ T.mark q,
      arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
          (sectorProgramGate v h K t) (m ≫ ω b) =
        ∑ b' : Fin (n * R) → Option V,
          if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
            (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
              ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b' 1),
                K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b 1))⟫_ℂ) •
              (m ≫ ω b')
          else 0)
    (Θ : wordSector z a' X v (clockPathWord q j (.branch k)) →ₗᵢ[ℂ]
      HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hrange : ∀ x, Θ x ∈
      ((sparsePrefixSpace n R V (n * R)).subtype.lTensor (HomSpace z.1 a' (T.mark q))).range)
    (hΘ : ∀ b : Fin (n * R) → Option V,
      EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
      ∀ m : z.1 ⟶ T.mark q, ∃ x : wordSector z a' X v (clockPathWord q j (.branch k)),
        (x : RingSpace z a' X (n * R)) =
          (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) ∧
        Θ x = (m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (x : wordSector z a' X v (clockPathWord q j (.branch k))) :
    Θ (sectorProgram z a' X X' v h K _ x) =
      ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) •
        (K q).toLinearMap.lTensor (HomSpace z.1 a' (T.mark q)) (Θ x) := by
  let κ : ℂ := ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ)
  let P := sectorProgram z a' X X' v h K (clockPathWord q j (.branch k))
  let L := (K q).toLinearMap.lTensor (HomSpace z.1 a' (T.mark q))
  choose! st hst hΘst using hΘ
  -- the program on the states that span the sector
  have key (b) (hb : EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R))
      (m : z.1 ⟶ T.mark q) : Θ (P (st b m)) = κ • L (Θ (st b m)) := by
    let t₀ := (finRotate (n * R)).symm j
    have ht₀ : finRotate (n * R) t₀ = j := Equiv.apply_symm_apply _ _
    have hsub : ((t₀ - j : Fin (n * R)) : ℕ) = n * R - 1 := by
      have := (val_sub_add_one_eq_iff t₀ j).2 ht₀
      omega
    let y : wordSector z a' X v (clockPathWord q j (.branch k)) :=
      ∑ b' : Fin (n * R) → Option V,
        if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
          (κ * ⟪A (EuclideanSpace.single b' 1), K q (A (EuclideanSpace.single b 1))⟫_ℂ) • st b' m
        else 0
    have hgate : (∑ t : Fin (n * R), ringOp a' (arcOp z X X'
        (show 1 + (n * R - 1) = n * R by omega) (t : ℤ) (sectorProgramGate v h K t)))
          (st b m : RingSpace z a' X (n * R)) = y := by
      refine (sum_apply _ _ _).trans
        ((Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (by simp)).trans ?_)
      · refine arcOp_sectorProgramGate_eq_zero z hz a' X X' hv h K t _
          (fun q' i hi hi' hN e ↦ ht ?_) (st b m).2
        exact (Equiv.eq_symm_apply _).2 (clockPathWord_eq_final hN e).2
      · rw [hst b hb m]
        refine (arcOp_ringRotation_pow z X X' hz a' _ _ t₀ j _).trans ?_
        rw [hsub, hω t₀ b hb m, map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        split_ifs with hb'
        · rw [map_smul, ht₀, ← hA _ hb, ← hA _ hb']
          exact congrArg (_ • ·) (hst b' hb' m).symm
        · exact map_zero _
    have hP : P (st b m) = y :=
      (congrArg (wordSector z a' X v _).orthogonalProjectionOnto hgate).trans
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y)
    have hKA := hK _ ((hA' _).2 hb)
    rw [hP, hΘst b hb m, map_sum]
    change _ = κ • ((m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] K q (A (EuclideanSpace.single b 1)))
    conv_rhs => rw [← sum_code_smul_map A hA' hKA, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    split_ifs with hb'
    · rw [map_smul, hΘst b' hb' m, TensorProduct.tmul_smul, smul_smul]
      rfl
    · rw [map_zero, TensorProduct.tmul_zero, smul_zero]
      rfl
  let D : Submodule ℂ (wordSector z a' X v (clockPathWord q j (.branch k))) :=
    LinearMap.eqLocus (Θ.toLinearMap ∘ₗ P.toLinearMap) (κ • (L ∘ₗ Θ.toLinearMap))
  have hD : ((sparsePrefixSpace n R V (n * R)).subtype.lTensor
      (HomSpace z.1 a' (T.mark q))).range ≤ D.map Θ.toLinearMap :=
    range_lTensor_code_le A hA' _ fun m b hb ↦ ⟨st b m, key b hb m, hΘst b hb m⟩
  obtain ⟨x', hx', e⟩ := hD (hrange x)
  obtain rfl : x' = x := Θ.injective e
  exact hx'

end CategoryTheory.Center
