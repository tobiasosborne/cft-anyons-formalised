/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensorPow
public import Mathlib.Data.ZMod.Basic
import CftAnyons.ForMathlib.FinRotatePow
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.Results.Nets.UltralocalCode.Words

/-!
# The refinement of the word bases

A cell is the union of two cells of the ring with twice as many cells. The exponential law splits an
exponential vector of a cell into the product of the exponential vectors of the two halves. So the
matrix elements between the word bases of the two rings are products over the cells of the coarse
ring, with one isometry for all cells.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace CftAnyons

open HilbertTensorPow (ptmul)

/-- A product over `2 n` factors, taken in pairs. -/
@[to_additive /-- A sum over `2 n` terms, taken in pairs. -/]
private theorem prod_fin_double {M : Type*} [CommMonoid M] {n m : ℕ} (hm : m = 2 * n) (F : ℕ → M) :
    ∏ l : Fin m, F l = ∏ p : Fin n, F (2 * p) * F (2 * p + 1) := by
  subst hm
  rw [Fin.prod_univ_eq_prod_range F, Fin.prod_univ_eq_prod_range fun p ↦ F (2 * p) * F (2 * p + 1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ,
      mul_assoc]

variable {K E E' H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {P P' : K →L[ℂ] K}
  {j : K → E} {j' : K → E'}

/-- If `P = P' + v P' v*`, an exponential vector of the range of `P` splits isometrically into two
exponential vectors of the range of `P'`. -/
private theorem exists_split (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E))
    (hin : ∀ f g, P f = f → P g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hin' : ∀ f g, P' f = f → P' g = g → ⟪j' f, j' g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hP' : IsStarProjection P') {v : K →L[ℂ] K} (hPP : P = P' + v * P' * star v) :
    ∃ D : E →ₗᵢ[ℂ] HilbertTensorPow E' 2, ∀ f, P f = f →
      D (j f) = ptmul ![j' (P' f), j' (P' (star v f))] := by
  have hid (h : K) : P' (P' h) = P' h := congr($(hP'.isIdempotentElem.eq) h)
  have hs (f g : K) : ⟪P' f, P' g⟫_ℂ = ⟪f, P' g⟫_ℂ := by
    rw [← hid g]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP'.isSelfAdjoint) _ _).trans
      (by rw [ContinuousLinearMap.coe_coe, hid, hid])
  obtain ⟨D, hD⟩ := exists_linearIsometry_of_inner_eq (𝕜 := ℂ) (fun f : {f | P f = f} ↦ j f)
    (fun f ↦ ptmul ![j' (P' f), j' (P' (star v (f : K)))]) (by rwa [← image_eq_range])
    fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ by
      rw [HilbertTensorPow.inner_ptmul, Fin.prod_univ_two, hin f g hf hg]
      change ⟪j' (P' f), j' (P' g)⟫_ℂ * ⟪j' (P' (star v f)), j' (P' (star v g))⟫_ℂ = _
      rw [hin' _ _ (hid _) (hid _), hin' _ _ (hid _) (hid _), ← Complex.exp_add, hs, hs,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← inner_add_right, ← ContinuousLinearMap.star_eq_adjoint]
      congr 2
      conv_rhs => rw [← (hg : P g = g), hPP]
      rfl
  exact ⟨D, fun f hf ↦ hD ⟨f, hf⟩⟩

variable [CompleteSpace E] {n m : ℕ} [NeZero n] [NeZero m] {V : HilbertTensorPow E n ≃ₗᵢ[ℂ] H}
  {V' : HilbertTensorPow E' m ≃ₗᵢ[ℂ] H}

/-- The matrix elements between the word bases of a ring and of the ring with twice as many bins are
products over the bins of the coarse ring, with the matrix of one isometry.
`module: ultralocal-code.exists` -/
theorem exists_pairMatrix {β β' : Type*} [DecidableEq β] (hm : m = 2 * n)
    (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E))
    (hin : ∀ f g, P f = f → P g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hin' : ∀ f g, P' f = f → P' g = g → ⟪j' f, j' g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hP' : IsStarProjection P') {u : ℝ → unitary (K →L[ℂ] K)}
    (hadd : ∀ x y f, (u (x + y) : K →L[ℂ] K) f = (u x : K →L[ℂ] K) ((u y : K →L[ℂ] K) f))
    (hPP : P = P' + (u (1 / m) : K →L[ℂ] K) * P' * star (u (1 / m) : K →L[ℂ] K))
    (hV : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      V (ptmul fun i ↦ j (f i)) = e (∑ i : Fin n, (u ((i : ℕ) / n) : K →L[ℂ] K) (f i)))
    (hV' : ∀ f : Fin m → K, (∀ i, P' (f i) = f i) →
      V' (ptmul fun i ↦ j' (f i)) = e (∑ i : Fin m, (u ((i : ℕ) / m) : K →L[ℂ] K) (f i)))
    {ε : HilbertBasis β ℂ E} {b : HilbertBasis (ZMod n → β) ℂ H}
    (hb : ∀ w, b w = V (ptmul fun i ↦ ε (w (ZMod.finEquiv n i))))
    {ε' : HilbertBasis β' ℂ E'} {b' : HilbertBasis (ZMod m → β') ℂ H}
    (hb' : ∀ w, b' w = V' (ptmul fun i ↦ ε' (w (ZMod.finEquiv m i)))) :
    ∃ d : β → β' × β' → ℂ,
      (∀ a a', HasSum (fun x ↦ starRingEnd ℂ (d a x) * d a' x) (if a = a' then 1 else 0)) ∧
      ∀ (w : ZMod n → β) (w' : ZMod m → β'), ⟪b' w', b w⟫_ℂ =
        ∏ p, d (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1)) := by
  obtain ⟨D, hD⟩ := exists_split hj hin hin' hP' hPP
  have hid (h : K) : P' (P' h) = P' h := congr($(hP'.isIdempotentElem.eq) h)
  refine ⟨fun a x ↦ ⟪ptmul ![ε' x.1, ε' x.2], D (ε a)⟫_ℂ, fun a a' ↦ ?_, fun w w' ↦ ?_⟩
  · have h := (ε'.tensorPow 2).hasSum_inner_mul_inner (D (ε a)) (D (ε a'))
    rw [D.inner_map_map, orthonormal_iff_ite.1 ε.orthonormal,
      ← (finTwoArrowEquiv β').symm.hasSum_iff] at h
    refine h.congr_fun fun x ↦ ?_
    have hx : ε' ∘ ((finTwoArrowEquiv β').symm x) = ![ε' x.1, ε' x.2] := by
      funext i
      fin_cases i <;> rfl
    simp only [Function.comp_apply, HilbertBasis.tensorPow_apply, hx, inner_conj_symm]
  · -- The letters of the two children of the parent `p`.
    let y (p : Fin n) : HilbertTensorPow E' 2 :=
      ptmul ![ε' (w' ((2 * p : ℕ) : ZMod m)), ε' (w' ((2 * p + 1 : ℕ) : ZMod m))]
    have key : (innerSL ℂ (b' w')) ∘L (V.toContinuousLinearEquiv : HilbertTensorPow E n →L[ℂ] H) =
        innerSL ℂ (ptmul fun p ↦ (D.toContinuousLinearMap.adjoint) (y p)) := by
      refine ext_ptmul_of_dense hj fun f hf ↦ ?_
      change ⟪b' w', V (ptmul _)⟫_ℂ = ⟪ptmul _, ptmul _⟫_ℂ
      let f' (k : ℕ) : K := if h : k < n then f ⟨k, h⟩ else 0
      have hf' (p : Fin n) : f' p = f p := by simp [f']
      let g (l : ℕ) : K := if l % 2 = 0 then P' (f' (l / 2)) else
        P' (star (u (1 / m) : K →L[ℂ] K) (f' (l / 2)))
      have hg₀ (p : Fin n) : g (2 * p) = P' (f p) := by simp [g, hf']
      have hg₁ (p : Fin n) : g (2 * p + 1) = P' (star (u (1 / m) : K →L[ℂ] K) (f p)) := by
        simp [g, hf', Nat.add_mod, show (2 * (p : ℕ) + 1) / 2 = p by omega]
      have hsum : ∑ p : Fin n, (u ((p : ℕ) / n) : K →L[ℂ] K) (f p) =
          ∑ l : Fin m, (u ((l : ℕ) / m) : K →L[ℂ] K) (g l) := by
        rw [sum_fin_double hm fun l ↦ (u ((l : ℕ) / m) : K →L[ℂ] K) (g l)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
        have h₀ : ((2 * p : ℕ) : ℝ) / m = (p : ℕ) / n := by
          rw [hm]
          push_cast
          field_simp
        rw [hg₀, hg₁, Nat.cast_succ, add_div, h₀, hadd, ← map_add]
        conv_lhs => rw [← hf p, hPP]
        rfl
      rw [hV f hf, hsum, ← hV' (fun l ↦ g l) fun l ↦ ?_, hb', V'.inner_map_map,
        HilbertTensorPow.inner_ptmul, HilbertTensorPow.inner_ptmul]
      · simp_rw [finEquiv_eq_natCast]
        rw [prod_fin_double hm fun l ↦ ⟪ε' (w' (l : ZMod m)), j' (g l)⟫_ℂ]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change _ = ⟪y p, D (j (f p))⟫_ℂ
        rw [hD _ (hf p), HilbertTensorPow.inner_ptmul, Fin.prod_univ_two, hg₀, hg₁]
        rfl
      · dsimp only [g]
        split_ifs <;> exact hid _
    have h := congr($key (ptmul fun i ↦ ε (w (ZMod.finEquiv n i))))
    change ⟪b' w', V (ptmul _)⟫_ℂ = ⟪ptmul _, ptmul _⟫_ℂ at h
    rw [hb, h, HilbertTensorPow.inner_ptmul, ← (ZMod.finEquiv n).toEquiv.prod_comp]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hp : (ZMod.finEquiv n p).val = p := by
      rw [finEquiv_eq_natCast, ZMod.val_natCast_of_lt p.isLt]
    simp [y, hp]

end CftAnyons
