/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.FPDimConjugate
public import CftAnyons.Results.Fusion.FPDimUnique

/-!
# Typed schemes of a fusion ring and integrality

Module `integral-scheme-dichotomy`. A typed scheme is a finite family of elements `X t` of full
support, such that for every type `t` some word of length at least two in the family has product
`k t • X t` with `k t ≥ 1`. Given a Frobenius–Perron dimension, a nonempty scheme exists exactly
when its basis values are integers. Products are taken in the order of the word.

## Main results

* `CftAnyons.FusionRing.IsFPDim.regular`: the regular element `∑ x, d x • x` and its powers.
* `CftAnyons.FusionRing.IsFPDim.isEmpty_of_scheme`: without integrality every scheme is empty.
* `CftAnyons.FusionRing.IsFPDim.exists_one_type_scheme`: the one-type scheme of the regular element.
* `CftAnyons.FusionRing.IsFPDim.integral_iff_exists_scheme`: the equivalence.
-/

public section

namespace CftAnyons.FusionRing.IsFPDim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] {F : FusionRing ι R}
  {d : R →+* ℝ}

/-- If the basis values of a Frobenius–Perron dimension are integers `e x`, the regular element
`X = ∑ x, e x • x` has full support, satisfies `X * y = e y • X`, and its positive powers are
multiples of it.
`module: integral-scheme-dichotomy.regular` -/
theorem regular (hd : F.IsFPDim d) (e : ι → ℤ) (he : ∀ x, (e x : ℝ) = d (F.basis x)) :
    let X := ∑ x, e x • F.basis x
    let D2 := ∑ x, e x ^ 2
    F.FullSupport X ∧ 1 ≤ D2 ∧ (∀ y, X * F.basis y = e y • X) ∧ X * X = D2 • X ∧
      ∀ s ≥ 1, X ^ s = D2 ^ (s - 1) • X := by
  intro X D2
  have he_one (x : ι) : 1 ≤ e x := by exact_mod_cast (he x).symm ▸ hd.one_le x
  have hX (x : ι) : F.basis.repr X x = e x := F.basis.repr_sum_self e ▸ rfl
  have hmul (y : ι) : X * F.basis y = e y • X := by
    refine F.basis.ext_elem fun w ↦ ?_
    rw [map_zsmul, Finsupp.smul_apply, hX, Finset.sum_mul]
    simp only [smul_mul_assoc, map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      repr_basis_mul_basis, smul_eq_mul]
    have key : d (F.basis w * F.basis (F.dual y)) = e w * e y := by
      rw [map_mul, hd.apply_dual, he, he]
    rw [basis_mul_basis, map_sum] at key
    simp only [map_nsmul, ← he, ← F.N_eq_N_dual_right] at key
    simp only [nsmul_eq_mul] at key
    rw [mul_comm (e y)]
    simp only [mul_comm (e _) (F.N _ _ _ : ℤ)]
    exact_mod_cast key
  have hsq : X * X = D2 • X := by
    conv_lhs => rw [show X * X = ∑ y, e y • (X * F.basis y) by
      simp only [← mul_smul_comm, ← Finset.mul_sum, X]]
    simp only [hmul, smul_smul, ← sq, ← Finset.sum_smul, D2]
  refine ⟨fun x ↦ (hX x).symm ▸ he_one x, ?_, hmul, hsq, fun s hs ↦ ?_⟩
  · exact (one_le_pow₀ (he_one F.unit)).trans
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (e x)) (Finset.mem_univ F.unit))
  · induction s, hs using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      rw [pow_succ, ih, smul_mul_assoc, hsq, smul_smul, ← pow_succ, Nat.sub_add_cancel hs,
        Nat.add_sub_cancel]

/-- If a Frobenius–Perron dimension has a nonintegral basis value, every finite scheme of elements
of full support is empty. `module: integral-scheme-dichotomy.no_scheme` -/
theorem isEmpty_of_scheme (hd : F.IsFPDim d) (h : ∃ x, ∀ n : ℤ, d (F.basis x) ≠ n)
    {T : Type*} [Finite T] (X : T → R) (w : T → List T) (k : T → ℕ)
    (hX : ∀ t, F.FullSupport (X t)) (hw : ∀ t, 2 ≤ (w t).length) (hk : ∀ t, 1 ≤ k t)
    (hprod : ∀ t, ((w t).map X).prod = k t • X t) : IsEmpty T := by
  by_contra hT
  rw [not_isEmpty_iff] at hT
  obtain ⟨K, δ, φ, -, hδ, y, hy⟩ := hd.exists_conj h
  let χ : R →+* ℂ := φ.comp δ
  have hlt (t : T) : ‖χ (X t)‖ < d (X t) :=
    hd.norm_lt χ y (X t) hy (hX t).isNonneg (hX t _) (hX t _)
  have hdpos (t : T) : 0 < d (X t) := (norm_nonneg _).trans_lt (hlt t)
  have hχpos (t : T) : 0 < ‖χ (X t)‖ := by
    refine norm_pos_iff.2 ((map_ne_zero φ).2 fun h0 ↦ (hdpos t).ne' ?_)
    rw [← Complex.ofReal_eq_zero, ← hδ, h0, ZeroMemClass.coe_zero]
  -- Take a type `u` where the ratio `M = ‖χ (X u)‖ / d (X u)` is maximal, and bound its word.
  obtain ⟨u, hu⟩ := Finite.exists_max fun t ↦ ‖χ (X t)‖ / d (X t)
  set M := ‖χ (X u)‖ / d (X u) with hM
  have hM_pos : 0 < M := div_pos (hχpos u) (hdpos u)
  have hM_lt : M < 1 := (div_lt_one (hdpos u)).2 (hlt u)
  have hle (t : T) : ‖χ (X t)‖ ≤ M * d (X t) := (div_le_iff₀ (hdpos t)).1 (hu t)
  have hlist (l : List T) : ‖χ (l.map X).prod‖ ≤ d (l.map X).prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, norm_mul]
      exact mul_le_mul (hlt t).le ih (norm_nonneg _) (hdpos t).le
  obtain ⟨a, b, l, hl⟩ : ∃ a b l, w u = a :: b :: l := by
    match w u, hw u with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hχu := congrArg (‖χ ·‖) (hprod u)
  have hdu := congrArg d (hprod u)
  simp only [hl, List.map_cons, List.prod_cons, map_mul, map_nsmul] at hχu hdu
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hχu hdu
  have hk_pos : (0 : ℝ) < k u := by exact_mod_cast hk u
  have hbound : k u * (M * d (X u)) ≤ M * M * (k u * d (X u)) := by
    calc k u * (M * d (X u)) = ‖χ (X a)‖ * (‖χ (X b)‖ * ‖χ (l.map X).prod‖) := by
          rw [hχu, hM, div_mul_cancel₀ _ (hdpos u).ne']
      _ ≤ (M * d (X a)) * ((M * d (X b)) * d (l.map X).prod) := by
          have := hdpos a
          have := hdpos b
          gcongr
          exacts [hle a, hle b, hlist l]
      _ = M * M * (k u * d (X u)) := by rw [← hdu]; ring
  rw [mul_left_comm (k u : ℝ) M] at hbound
  have hsq : M * M < M := mul_lt_of_lt_one_left hM_pos hM_lt
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hsq (mul_pos hk_pos (hdpos u)))) hbound

/-- If a Frobenius–Perron dimension takes integer values on the basis, then for every `s ≥ 2` some
element `X` of full support satisfies `X ^ s = k • X` with `k ≥ 1`.
`module: integral-scheme-dichotomy.iff` -/
theorem exists_one_type_scheme (hd : F.IsFPDim d) (h : ∀ x, ∃ n : ℤ, d (F.basis x) = n) {s : ℕ}
    (hs : 2 ≤ s) : ∃ (X : R) (k : ℕ), F.FullSupport X ∧ 1 ≤ k ∧ X ^ s = k • X := by
  choose e he using h
  obtain ⟨hX, hD, -, -, hpow⟩ := hd.regular e fun x ↦ (he x).symm
  have hk := one_le_pow₀ hD (n := s - 1)
  refine ⟨_, ((∑ x, e x ^ 2) ^ (s - 1)).toNat, hX, by lia, ?_⟩
  rw [hpow s (by lia), ← natCast_zsmul, Int.toNat_of_nonneg (by lia)]

/-- The basis values of a given Frobenius–Perron dimension are integers if and only if a nonempty
finite scheme of elements of full support exists. `module: integral-scheme-dichotomy.iff` -/
theorem integral_iff_exists_scheme (hd : F.IsFPDim d) : (∀ x, ∃ n : ℤ, d (F.basis x) = n) ↔
    ∃ (n : ℕ) (X : Fin (n + 1) → R) (w : Fin (n + 1) → List (Fin (n + 1))) (k : Fin (n + 1) → ℕ),
      (∀ t, F.FullSupport (X t)) ∧ (∀ t, 2 ≤ (w t).length) ∧ (∀ t, 1 ≤ k t) ∧
      ∀ t, ((w t).map X).prod = k t • X t := by
  constructor
  · intro h
    obtain ⟨X, k, hX, hk, hpow⟩ := hd.exists_one_type_scheme h le_rfl
    exact ⟨0, fun _ ↦ X, fun _ ↦ [0, 0], fun _ ↦ k, fun _ ↦ hX, fun _ ↦ le_rfl, fun _ ↦ hk,
      fun _ ↦ by simpa [sq] using hpow⟩
  · rintro ⟨n, X, w, k, hX, hw, hk, hprod⟩
    by_contra! h
    exact (hd.isEmpty_of_scheme h X w k hX hw hk hprod).false 0

end CftAnyons.FusionRing.IsFPDim
