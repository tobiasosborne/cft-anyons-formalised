/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.WindowOperator
import CftAnyons.Results.Nets.RunOperators

/-! # Fibres of the cut code and window operators

The encodings at different places have orthogonal ranges, and the shift of the bins moves all places
by one bin. On the encoding at `x` a window operator acts as the operator that belongs to the mask of
`x`, if that operator acts only on the slots of the labels in the window. For this the letters of the
labels outside the window are first replaced by the auxiliary letter and then written back. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

open HilbertTensorPow
open scoped InnerProductSpace

/-- The encodings at different places have orthogonal ranges. -/
theorem inner_wordFibre {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    {x y : Fin N → ZMod n × Fin g} (h : x ≠ y) (ξ η : HilbertTensorPow H N) :
    ⟪wordFibre b B x ξ, wordFibre b B y η⟫_ℂ = 0 := by
  refine (b.tensorPow N).inner_eq_zero_of_basis (b.tensorPow N)
    (wordFibre b B x).toContinuousLinearMap (wordFibre b B y).toContinuousLinearMap
    (fun e f ↦ ?_) ξ η
  simp only [HilbertBasis.tensorPow_apply, LinearIsometry.coe_toContinuousLinearMap,
    wordFibre_ptmul]
  exact B.orthonormal.inner_eq_zero fun he ↦
    h (congrArg Prod.fst (placedWord_injective (a₁ := (x, e)) (a₂ := (y, f)) he))

/-- The shift of the bins moves all places by one bin. -/
theorem shift_wordFibre {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) (x : Fin N → ZMod n × Fin g) (ξ : HilbertTensorPow H N) :
    S (wordFibre b B x ξ) = wordFibre b B (fun l ↦ ((x l).1 + 1, (x l).2)) ξ := by
  refine DFunLike.congr_fun ((b.tensorPow N).ext_clm
    (S := S ∘L (wordFibre b B x).toContinuousLinearMap)
    (T := (wordFibre b B fun l ↦ ((x l).1 + 1, (x l).2)).toContinuousLinearMap) fun e ↦ ?_) ξ
  simp only [HilbertBasis.tensorPow_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, wordFibre_ptmul, hS _, placedWord_shift]

/-! ### Replacing the letters of the labels outside the window -/

section refill

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N n g : ℕ} {A : Set (ZMod n)} (b : HilbertBasis J ℂ H) (j₀ : J) (c : Mask A N g)

private def tens (a : Fin N → H →L[ℂ] H) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  ((List.finRange N).map fun i ↦ place i (a i)).prod

private theorem tens_ptmul (a : Fin N → H →L[ℂ] H) (v : Fin N → H) :
    tens a (ptmul v) = ptmul fun i ↦ a i (v i) := by
  have key (l : List (Fin N)) (hl : l.Nodup) : (l.map fun i ↦ place i (a i)).prod (ptmul v) =
      ptmul fun i ↦ if i ∈ l then a i (v i) else v i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl.2, place_ptmul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · simp [hj]
  exact (key _ (List.nodup_finRange N)).trans (congrArg ptmul (funext fun i ↦ by simp))

open Classical in
/-- Replace `j₀` by the letter `e l` in the slots of the labels that the mask does not show. -/
private def refill (e : Fin N → J) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  tens fun l ↦ if ∀ j, c j l = none then InnerProductSpace.rankOne ℂ (b (e l)) (b j₀) else 1

variable {c}

private theorem commute_refill {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (h : IsSlotLocal c T) (e : Fin N → J) : Commute T (refill b j₀ c e) := by
  refine Commute.list_prod_right _ _ fun a ha ↦ ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
  dsimp only
  split_ifs with hl
  · exact h l hl _
  · rw [map_one]; exact Commute.one_right _

open Classical in
private theorem refill_ptmul (e f : Fin N → J) (hf : ∀ l, (∀ j, c j l = none) → f l = j₀) :
    refill b j₀ c e (ptmul (b ∘ f)) =
      ptmul (b ∘ fun l ↦ if ∀ j, c j l = none then e l else f l) := by
  rw [refill, tens_ptmul]
  congr 1
  funext l
  by_cases hl : ∀ j, c j l = none
  · simp only [ite_eq_left hl, Function.comp_apply, hf l hl, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  · simp only [ite_eq_right hl, Function.comp_apply, one_apply_eq_self]

variable {b j₀}
  {S : lp (fun _ : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} ↦ ℂ) 2 →ₗᵢ[ℂ]
    HilbertTensorPow H N}

/-- Writing `j₀` into all slots that the mask does not show is the projection onto the range of
`S`. -/
private theorem refill_eq (hS : ∀ e, S (ell2Basis _ e) = ptmul (b ∘ e.1)) :
    refill b j₀ c (fun _ ↦ j₀) = S.toContinuousLinearMap ∘L adjoint S.toContinuousLinearMap := by
  classical
  refine (b.tensorPow N).ext_clm fun e ↦ ?_
  rw [HilbertBasis.tensorPow_apply, ContinuousLinearMap.comp_apply]
  by_cases he : ∀ l, (∀ j, c j l = none) → e l = j₀
  · rw [refill_ptmul b j₀ _ e he, ← hS ⟨e, he⟩, adjoint_apply_self]
    change _ = S _
    rw [hS]
    congr 2
    funext l
    split_ifs with hl
    · exact (he l hl).symm
    · rfl
  · push Not at he
    obtain ⟨l, hl, hel⟩ := he
    have h₁ : adjoint S.toContinuousLinearMap (ptmul (b ∘ e)) = 0 := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [adjoint_inner_left, inner_zero_left]
      refine DFunLike.congr_fun ((ell2Basis _).ext_clm
        (S := innerSL ℂ (ptmul (b ∘ e)) ∘L S.toContinuousLinearMap) (T := 0) fun f ↦ ?_) y
      change ⟪ptmul (b ∘ e), S (ell2Basis _ f)⟫_ℂ = 0
      rw [hS, ← HilbertBasis.tensorPow_apply, ← HilbertBasis.tensorPow_apply]
      exact (b.tensorPow N).orthonormal.inner_eq_zero fun h ↦ hel (h ▸ f.2 l hl)
    rw [h₁, map_zero, refill, tens_ptmul, ← norm_eq_zero, norm_ptmul]
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    simp only [ite_eq_left hl, Function.comp_apply, InnerProductSpace.rankOne_apply,
      b.orthonormal.inner_eq_zero hel.symm, zero_smul, norm_zero]

/-- A slot-local operator preserves the range of `S`. -/
private theorem slotLocal_apply (hS : ∀ e, S (ell2Basis _ e) = ptmul (b ∘ e.1))
    {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N} (h : IsSlotLocal c T) (ξ) :
    S (adjoint S.toContinuousLinearMap (T (S ξ))) = T (S ξ) := by
  have h₁ (z) : S (adjoint S.toContinuousLinearMap z) = refill b j₀ c (fun _ ↦ j₀) z := by
    rw [refill_eq hS]; rfl
  have h₂ := DFunLike.congr_fun (commute_refill b j₀ h fun _ ↦ j₀).eq (S ξ)
  simp only [mul_apply_eq_comp] at h₂
  rw [h₁, ← h₂, ← h₁, adjoint_apply_self]

/-- The words of different masks are different, so the blocks are orthogonal. -/
private theorem orthogonalFamily {V : ∀ c : Mask A N g,
      lp (fun _ : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} ↦ ℂ) 2 →ₗᵢ[ℂ]
        lp (fun _ : A → CutLetter (Fin N) g J ↦ ℂ) 2}
    (hV : ∀ c e, V c (ell2Basis _ e) = ell2Basis _ fun j l ↦ (c j l).map fun o ↦ (o, e.1 l)) :
    OrthogonalFamily ℂ (fun c : Mask A N g ↦
      lp (fun _ : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} ↦ ℂ) 2) V :=
  fun c d h ↦ (ell2Basis _).inner_eq_zero_of_basis (ell2Basis _) (V c).toContinuousLinearMap
    (V d).toContinuousLinearMap fun e f ↦ by
      simp only [LinearIsometry.coe_toContinuousLinearMap, hV]
      refine (ell2Basis _).orthonormal.inner_eq_zero fun he ↦ h (funext fun j ↦ funext fun l ↦ ?_)
      simpa [Option.map_map, Function.comp_def] using
        congrArg (Option.map Prod.fst) (congrFun (congrFun he j) l)

end refill

/-! ### Window operators -/

/-- On the encoding at the places `x` the window operator acts as the operator that belongs to the
mask of `x`. -/
theorem windowOp_wordFibre {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    [NeZero n] {A : Set (ZMod n)} (j₀ : J)
    {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ}
    (x : Fin N → ZMod n × Fin g) (hT : IsSlotLocal (placeMask A x) (T (placeMask A x)))
    (ξ : HilbertTensorPow H N) :
    windowOp b B j₀ T z (wordFibre b B x ξ) = wordFibre b B x (T (placeMask A x) ξ) := by
  classical
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  obtain ⟨V, S, hV, hS, hO⟩ := exists_windowOp (A := A) b B j₀
  refine DFunLike.congr_fun ((b.tensorPow N).ext_clm
    (S := windowOp b B j₀ T z ∘L (wordFibre b B x).toContinuousLinearMap)
    (T := (wordFibre b B x).toContinuousLinearMap ∘L T (placeMask A x)) fun e ↦ ?_) ξ
  set c := placeMask A x with hc
  obtain ⟨f, hf, hrun⟩ := exists_isometry_onRun_ell2Basis B A (placedWord x e)
  have habs (l : Fin N) : (∀ j, c j l = none) ↔ (x l).1 ∉ A := placeMask_eq_none_iff
  -- a word with the places `x` and the letters of `e` off the window, read on the window
  have hword (e' : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀}) :
      f (V c (ell2Basis _ e')) =
        B (placedWord x fun l ↦ if ∀ j, c j l = none then e l else e'.1 l) := by
    rw [hV, ← hf _ fun j hj ↦ ?_]
    · congr 2
      funext j l
      by_cases hx : (x l).1 = j <;> simp [placedWord, hx, hc, placeMask]
    · funext l
      by_cases hx : (x l).1 = j
      · have hl : ∀ j, c j l = none := (habs l).2 (hx ▸ hj)
        simp only [placedWord, hx, ite_eq_left hl]
      · simp only [placedWord, hx, ite_false]
  -- writing the letters of `e` into the other slots corresponds to the isometry `f`
  have key (ζ) : wordFibre b B x (refill b j₀ c e (S c ζ)) = f (V c ζ) := by
    refine DFunLike.congr_fun ((ell2Basis _).ext_clm
      (S := (wordFibre b B x).toContinuousLinearMap ∘L refill b j₀ c e ∘L
        (S c).toContinuousLinearMap)
      (T := f.toContinuousLinearMap ∘L (V c).toContinuousLinearMap) fun e' ↦ ?_) ζ
    change wordFibre b B x (refill b j₀ c e (S c (ell2Basis _ e'))) = f (V c (ell2Basis _ e'))
    rw [hS, refill_ptmul b j₀ e e'.1 e'.2, wordFibre_ptmul, hword]
    congr!
  let e' : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} :=
    ⟨fun l ↦ if ∀ j, c j l = none then j₀ else e l, fun l hl ↦ ite_eq_left hl⟩
  have he' : (fun l ↦ if ∀ j, c j l = none then e l else e'.1 l) = e := by
    funext l
    by_cases hl : ∀ j, c j l = none
    · exact ite_eq_left hl
    · exact (ite_eq_right hl).trans (ite_eq_right hl)
  have hfill : refill b j₀ c e (S c (ell2Basis _ e')) = ptmul (b ∘ e) := by
    rw [hS, refill_ptmul b j₀ e e'.1 e'.2]
    convert congrArg (fun e : Fin N → J ↦ (ptmul (b ∘ e) : HilbertTensorPow H N)) he'
  have hcomm := DFunLike.congr_fun (commute_refill b j₀ hT e).eq (S c (ell2Basis _ e'))
  simp only [mul_apply_eq_comp] at hcomm
  rw [HilbertBasis.tensorPow_apply]
  change windowOp b B j₀ T z (wordFibre b B x (ptmul (b ∘ e))) =
    wordFibre b B x (T c (ptmul (b ∘ e)))
  rw [wordFibre_ptmul, hO, show B (placedWord x e) = f (V c (ell2Basis _ e')) by rw [hword, he'],
    hrun, familyBlock_isometry (orthogonalFamily hV), ← key]
  change wordFibre b B x (refill b j₀ c e (S c (adjoint _ (T c (S c (ell2Basis _ e')))))) = _
  rw [slotLocal_apply (hS c) hT, ← hcomm, hfill]

/-- A window operator is supported on its window. -/
theorem isBinSupportedOn_windowOp {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    [NeZero n] {A : Set (ZMod n)} (j₀ : J)
    {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ} :
    IsBinSupportedOn B A (windowOp b B j₀ T z) := by
  obtain ⟨V, S, -, -, hO⟩ := exists_windowOp (A := A) b B j₀
  rw [hO]
  exact isBinSupportedOn_onRun B A _

/-- A window operator is unitary if the operators of all masks are unitary and slot local and the
scalar has modulus one. -/
theorem windowOp_mem_unitary {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    [NeZero n] {A : Set (ZMod n)} (j₀ : J)
    {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ}
    (hT : ∀ c, T c ∈ unitary _) (hl : ∀ c, IsSlotLocal c (T c)) (hz : ‖z‖ = 1) :
    windowOp b B j₀ T z ∈ unitary (𝒟 →L[ℂ] 𝒟) := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  obtain ⟨V, S, hV, hS, hO⟩ := exists_windowOp (A := A) b B j₀
  have hz₁ : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  -- the blocks of two families multiply if the second one is slot local
  have hmul (P Q : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) (c : Mask A N g)
      (hQ : IsSlotLocal c Q) (hPQ : P * Q = 1) :
      (adjoint (S c).toContinuousLinearMap ∘L P ∘L (S c).toContinuousLinearMap) *
        (adjoint (S c).toContinuousLinearMap ∘L Q ∘L (S c).toContinuousLinearMap) = 1 := by
    refine ContinuousLinearMap.ext fun ζ ↦ ?_
    change adjoint _ (P (S c (adjoint _ (Q (S c ζ))))) = ζ
    rw [slotLocal_apply (hS c) hQ, ← mul_apply_eq_comp, hPQ]
    exact adjoint_apply_self (S c) ζ
  have hstar (c : Mask A N g) :
      star (adjoint (S c).toContinuousLinearMap ∘L T c ∘L (S c).toContinuousLinearMap) =
        adjoint (S c).toContinuousLinearMap ∘L star (T c) ∘L (S c).toContinuousLinearMap := by
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  rw [hO]
  refine onRun_mem_unitary B A ?_
  rw [Unitary.mem_iff, familyBlock_star, familyBlock_mul (orthogonalFamily hV),
    familyBlock_mul (orthogonalFamily hV), mul_comm z, hz₁]
  simp only [hstar, hmul _ _ _ (hl _) (Unitary.star_mul_self_of_mem (hT _)),
    hmul _ _ _ (hl _).star (Unitary.mul_star_self_of_mem (hT _)), familyBlock_one, and_self]

/-- A common bound of the operators of all masks and of the scalar bounds the window operator. -/
theorem norm_windowOp_le {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    [NeZero n] {A : Set (ZMod n)} (j₀ : J)
    {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hT : ∀ c, ‖T c‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖windowOp b B j₀ T z‖ ≤ M := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  obtain ⟨V, S, hV, -, hO⟩ := exists_windowOp (A := A) b B j₀
  rw [hO]
  refine (norm_onRun_le B A _).trans
    (norm_familyBlock_le (orthogonalFamily hV) hM (fun c ↦ ?_) hz)
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hT c))))
  · exact (LinearIsometryEquiv.norm_map adjoint _).trans_le
      (LinearIsometry.norm_toContinuousLinearMap_le _)
  · exact LinearIsometry.norm_toContinuousLinearMap_le _

/-- The adjoint of a window operator is the window operator of the adjoints. -/
theorem windowOp_star {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    [NeZero n] {A : Set (ZMod n)} (j₀ : J)
    {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ} :
    star (windowOp b B j₀ T z) = windowOp b B j₀ (fun c ↦ star (T c)) (star z) := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  obtain ⟨V, S, -, -, hO⟩ := exists_windowOp (A := A) b B j₀
  rw [hO, hO, ← onRun_star, familyBlock_star]
  simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc]

end CftAnyons
