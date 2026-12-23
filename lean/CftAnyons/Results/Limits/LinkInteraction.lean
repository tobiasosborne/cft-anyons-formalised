/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
import CftAnyons.ForMathlib.HermitianKronecker

/-!
# A local interaction of spins and links with any low band

The Hamiltonian of links on a ring is a cyclic nearest-neighbour energy whose factors are Hermitian
matrices, the same at every site.
-/

@[expose] public section

open ContinuousLinearMap Matrix
open scoped Kronecker

namespace CftAnyons

noncomputable section

section Pair

variable {n : ℕ} [NeZero n] {X : Type*} [Fintype X] [DecidableEq X]

/-- The operator on words of length `n` that acts by the matrix `T` on the letters `j`, `j + 1`. -/
private def bondAt (j : ZMod n) :
    Matrix (X × X) (X × X) ℂ →ₗ[ℂ]
      EuclideanSpace ℂ (ZMod n → X) →L[ℂ] EuclideanSpace ℂ (ZMod n → X) where
  toFun T := Matrix.toEuclideanCLM (𝕜 := ℂ) (of fun x y ↦
    if ∀ i, i ≠ j → i ≠ j + 1 → x i = y i then T (x j, x (j + 1)) (y j, y (j + 1)) else 0)
  map_add' S T := by
    rw [← map_add]
    congr 1
    ext x y
    simp only [of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c T := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x y
    simp only [of_apply, Matrix.smul_apply]
    split_ifs <;> simp

private theorem pairAt_eq_bondAt (A B : Matrix X X ℂ) (j : ZMod n) :
    pairAt A B j = bondAt j (A ⊗ₖ B) := rfl

private theorem adjoint_bondAt (j : ZMod n) (T : Matrix (X × X) (X × X) ℂ) :
    adjoint (bondAt j T) = bondAt j Tᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) _) = Matrix.toEuclideanCLM (𝕜 := ℂ) _
  rw [← map_star]
  congr 1
  ext x y
  simp only [star_apply, of_apply, conjTranspose_apply, apply_ite star, star_zero, eq_comm]

private theorem monomialOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) (c : ι → ℂ) :
    monomialOp f c = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (of fun x y ↦ if x = f y then c y else 0) := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun y ↦ ?_)
  ext x
  simp [monomialOp]

/-- A diagonal bond matrix that reads the first letter only. -/
private theorem monomialOp_id_eq_sum_bondAt (p : X → Prop) [DecidablePred p] :
    monomialOp id (fun x : ZMod n → X ↦ ((Finset.univ.filter fun j ↦ p (x j)).card : ℂ)) =
      ∑ j, bondAt j (diagonal fun z ↦ if p z.1 then 1 else 0) := by
  rw [monomialOp_eq]
  simp only [bondAt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← map_sum]
  congr 1
  ext x y
  simp only [of_apply, id_eq, Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.sum_boole]
  · rw [ite_eq_right hxy, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · refine diagonal_apply_ne _ fun h' ↦ hxy (funext fun i ↦ ?_)
      rw [Prod.mk.injEq] at h'
      by_cases hi : i = j
      · exact hi ▸ h'.1
      · by_cases hi' : i = j + 1
        · exact hi' ▸ h'.2
        · exact h i hi hi'
    · rfl

end Pair

section Ring

variable {n d : ℕ} [NeZero n]

/-- The bond matrix of a move: the second site of the bond moves its spin and adds to its register,
the first site subtracts from its register. -/
private def moveMatrix (b : ZMod n → Fin d × Fin d) :
    Matrix (LinkLetter n d × LinkLetter n d) (LinkLetter n d × LinkLetter n d) ℂ :=
  of fun x y ↦ if x = ((y.1.1, y.1.2 - (fun i ↦ b (i - 1), 1)), (y.2.1 + (b 0).1, y.2.2 + (b, 1)))
    then weylPhase (b 0) y.2.1 else 0

private theorem linkRingMove_add_one (hn : 2 ≤ n) (j : ZMod n) (b : ZMod n → Fin d × Fin d) :
    linkRingMove n d (j + 1) b = bondAt j (moveMatrix b) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hj : j ≠ j + 1 := by simp
  rw [linkRingMove, monomialOp_eq]
  simp only [bondAt, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext x y
  simp only [of_apply, moveMatrix, ← ite_and, add_sub_cancel_right, Function.update_of_ne hj]
  refine if_congr ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ funext fun i ↦ ?_⟩ rfl rfl
  · subst h
    refine ⟨fun i hi hi' ↦ by simp [hi, hi'], ?_⟩
    simp
  · rw [Prod.mk.injEq] at h'
    by_cases hi : i = j
    · subst hi
      simp [h'.1]
    · by_cases hi' : i = j + 1
      · subst hi'
        simp [hi, h'.2]
      · simp [hi, hi', h i hi hi']

/-- The Hamiltonian of links is one cyclic nearest-neighbour energy with Hermitian factors.
`module: link-interaction.pair` -/
theorem exists_pairEnergy_eq_linkRing {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (τ : ℝ) :
    ∃ P Q : LinkLetter n d × LinkLetter n d → Matrix (LinkLetter n d) (LinkLetter n d) ℂ,
      (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ pairEnergy n P Q = linkRing K τ := by
  let a (b : ZMod n → Fin d × Fin d) : ℂ :=
    linkRoot n (cutCoefficient (fun i : ZMod n ↦ i) fun i ↦ i + 1) (weylCoeff K b)
  let T : Matrix (LinkLetter n d × LinkLetter n d) (LinkLetter n d × LinkLetter n d) ℂ :=
    ((τ⁻¹ ^ n : ℝ) : ℂ) • ((diagonal fun z ↦ if z.1.2 ≠ 0 then 1 else 0) +
      (τ : ℂ) • ∑ b, (a b • moveMatrix b + (starRingEnd ℂ (a b)) • (moveMatrix b)ᴴ))
  have hT : T.IsHermitian := by
    have h₀ : (diagonal fun z : LinkLetter n d × LinkLetter n d ↦
        if z.1.2 ≠ 0 then (1 : ℂ) else 0).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (by ext; simp [apply_ite])
    have h₁ : (∑ b, (a b • moveMatrix b +
        (starRingEnd ℂ (a b)) • (moveMatrix b)ᴴ)).IsHermitian := by
      simp [IsHermitian, conjTranspose_sum, conjTranspose_smul, add_comm]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, h₀.eq, h₁.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, T]
  obtain ⟨P, Q, hPQ, h⟩ := hT.exists_eq_sum_kronecker
  refine ⟨P, Q, hPQ, ?_⟩
  calc pairEnergy n P Q = ∑ j, bondAt j T := by
        simp only [pairEnergy, pairAt_eq_bondAt, h, map_sum]
    _ = ((τ⁻¹ ^ n : ℝ) : ℂ) • (∑ j, bondAt j (diagonal fun z ↦ if z.1.2 ≠ 0 then 1 else 0) +
        (τ : ℂ) • ∑ j, ∑ b, (a b • linkRingMove n d (j + 1) b +
          (starRingEnd ℂ (a b)) • adjoint (linkRingMove n d (j + 1) b))) := by
        simp only [T, map_smul, map_add, map_sum, linkRingMove_add_one hn, adjoint_bondAt,
          Finset.smul_sum, Finset.sum_add_distrib, smul_add]
    _ = linkRing K τ := by
        rw [← monomialOp_id_eq_sum_bondAt fun z : LinkLetter n d ↦ z.2 ≠ 0]
        exact congrArg (fun S ↦ ((τ⁻¹ ^ n : ℝ) : ℂ) • (monomialOp id _ + (τ : ℂ) • S))
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun j ↦ ∑ b,
            (a b • linkRingMove n d j b + (starRingEnd ℂ (a b)) • adjoint (linkRingMove n d j b)))

end Ring

end

end CftAnyons
