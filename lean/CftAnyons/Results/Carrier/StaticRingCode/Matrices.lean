/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
import CftAnyons.ForMathlib.FinRotatePow

/-!
# The matrices of the static chain

The matrices of the chain on one and on two letters are Hermitian if the coupled matrices are. The
matrix elements of the chain Hamiltonian between words are sums of matrix elements of placed
matrices, with a diagonal part that counts the letters not allowed at their sites.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace CftAnyons

variable {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

omit [DecidableEq X] in
/-- The one-letter matrix of the chain is Hermitian.
Auxiliary to `module: static-ring-code.terms`. -/
theorem isHermitian_chainSite {P Q : S → Matrix X X ℂ}
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) (R : ℕ) (τ : ℝ) (i : ℕ) :
    (chainSite R P Q τ i).IsHermitian := by
  have hh (α : S) : (P α * P α + Q α * Q α).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, (hPQ α).1.eq,
      (hPQ α).2.eq]
  refine IsHermitian.ext fun p q ↦ ?_
  simp only [chainSite]
  generalize p 0 = a
  generalize q 0 = b
  rcases a with x | _ | α <;> rcases b with y | _ | β <;> try exact star_zero _
  · dsimp only
    split_ifs
    · rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
      exact congrArg _ (Finset.sum_congr rfl fun α _ ↦ (hh α).apply y x)
    · exact star_zero _
  · dsimp only
    by_cases h : α = β
    · subst h
      split_ifs <;> simp
    · simp [h, Ne.symm h]

omit [Fintype X] [DecidableEq X] [Fintype S] in
/-- The two-letter matrix of the chain is Hermitian.
Auxiliary to `module: static-ring-code.terms`. -/
theorem isHermitian_chainBond {P Q : S → Matrix X X ℂ}
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) (R : ℕ) (τ : ℝ) (i : ℕ) :
    (chainBond R P Q τ i).IsHermitian := by
  have hP (g : ℝ) (α : S) (c : Prop) [Decidable c] (x y : X) :
      star (if c then (g : ℂ) * P α x y else 0) = if c then (g : ℂ) * P α y x else 0 := by
    split_ifs
    · rw [star_mul', (hPQ α).1.apply, Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  have hQ (g : ℝ) (α : S) (c : Prop) [Decidable c] (x y : X) :
      star (if c then -(g : ℂ) * Q α x y else 0) = if c then -(g : ℂ) * Q α y x else 0 := by
    split_ifs
    · rw [star_mul', star_neg, (hPQ α).2.apply, Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  have hh (α β : S) : star (if i ≠ 0 ∧ i + 1 ≠ R ∧ α = β then (-1 : ℂ) else 0) =
      if i ≠ 0 ∧ i + 1 ≠ R ∧ β = α then -1 else 0 := by
    simp only [eq_comm (a := β)]
    split_ifs <;> simp
  refine IsHermitian.ext fun p q ↦ ?_
  simp only [chainBond]
  generalize p 0 = a
  generalize p 1 = a'
  generalize q 0 = b
  generalize q 1 = b'
  rcases a with x | _ | α <;> rcases a' with x' | _ | α' <;> rcases b with y | _ | β <;>
    rcases b' with y' | _ | β' <;>
    first
    | exact star_zero _
    | exact hP _ _ _ _ _
    | exact hQ _ _ _ _ _
    | exact hh _ _

private theorem inner_toEuclideanCLM_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (w u : ι) :
    ⟪EuclideanSpace.single w (1 : ℂ), Matrix.toEuclideanCLM (𝕜 := ℂ) M
      (EuclideanSpace.single u 1)⟫_ℂ = M w u := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change (M *ᵥ Pi.single u 1) w = _
  rw [mulVec_single_one]
  rfl

/-- The matrix elements of a placed matrix between words.
Auxiliary to `module: static-ring-code.code`. -/
theorem inner_chainAt {N : ℕ} [NeZero N] (k : ℕ)
    (t : Matrix (Fin k → ChainLetter X S) (Fin k → ChainLetter X S) ℂ) (j : ZMod N)
    (w u : ZMod N → ChainLetter X S) :
    ⟪(EuclideanSpace.single w 1 : ChainWords N X S), chainAt k t j (EuclideanSpace.single u 1)⟫_ℂ =
      if ∀ i, (∀ a : Fin k, i ≠ j + (a.val : ZMod N)) → w i = u i then
        t (fun a ↦ u (j + (a.val : ZMod N))) (fun a ↦ w (j + (a.val : ZMod N))) else 0 :=
  inner_toEuclideanCLM_single _ w u

private theorem monomialOp_id_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) (u : ι) :
    monomialOp id c (EuclideanSpace.single u 1) = c u • EuclideanSpace.single u (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ
    (fun x ↦ c x • EuclideanSpace.single (id x) (1 : ℂ)) u
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact h

/-- The matrix elements of the chain Hamiltonian minus a constant between words.
Auxiliary to `module: static-ring-code.code`. -/
theorem inner_chainHamiltonian_sub {n R : ℕ} [NeZero (n * R)] (P Q : S → Matrix X X ℂ) (e : ℂ)
    (w u : ZMod (n * R) → ChainLetter X S) :
    ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
      (chainHamiltonian n R P Q - e • 1) (EuclideanSpace.single u 1)⟫_ℂ =
      (R : ℂ) ^ 32 * ∑ j : Fin (n * R),
        (⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
            chainAt 1 (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ (j.val % R)) (j.val : ZMod (n * R))
              (EuclideanSpace.single u 1)⟫_ℂ +
          ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
            chainAt 2 (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ (j.val % R)) (j.val : ZMod (n * R))
              (EuclideanSpace.single u 1)⟫_ℂ) +
        if w = u then (∑ j : Fin (n * R), (R : ℂ) ^ 36 *
          if (u (j.val : ZMod (n * R))).allowed (j.val % R) then 0 else 1) - e else 0 := by
  have hcard : ((Finset.univ.filter fun j : ZMod (n * R) ↦ ¬(u j).allowed (j.val % R)).card : ℂ) =
      ∑ j : Fin (n * R), if (u (j.val : ZMod (n * R))).allowed (j.val % R) then 0 else 1 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine (Fintype.sum_equiv (ZMod.finEquiv (n * R)).toEquiv _ _ fun j ↦ ?_).symm
    change _ = ((if ¬(u (ZMod.finEquiv (n * R) j)).allowed
      ((ZMod.finEquiv (n * R) j).val % R) then 1 else 0 : ℕ) : ℂ)
    rw [finEquiv_eq_natCast, ZMod.val_natCast_of_lt j.isLt]
    split_ifs <;> simp_all
  have h1 : ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S), EuclideanSpace.single u 1⟫_ℂ =
      if w = u then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    exact Pi.single_apply u (1 : ℂ) w
  simp only [chainHamiltonian, sub_apply, add_apply, smul_apply, sum_apply, one_apply_eq_self,
    monomialOp_id_single, inner_sub_right, inner_add_right, inner_smul_right, inner_sum, h1, hcard,
    Complex.ofReal_natCast, ← Finset.mul_sum]
  split_ifs <;> ring

end CftAnyons
