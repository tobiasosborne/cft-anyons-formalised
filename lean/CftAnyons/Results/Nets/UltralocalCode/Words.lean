/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.FinRotate
import CftAnyons.ForMathlib.FinRotatePow
import CftAnyons.ForMathlib.MultilinearDenseSpan

/-!
# Word bases from the exponential law

Let `e` be an exponential map and `P` a projection on its source. A copy `E` of the closed span of
the `e f` with `P f = f` is given by the vectors `j f` that correspond to the `e f`. Let `V` be a
unitary from the `n`-th tensor power of `E` onto the target of `e` that sends the product of the
`j (f i)` with `P (f i) = f i` to `e (∑ i, u (i / n) (f i))`. A
Hilbert basis of `E` gives a Hilbert basis of the target, indexed by the words over the ring of `n`
bins, and the unitary that acts on the exponential vectors as `u (1 / n)` is the shift of the bins.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace CftAnyons

open HilbertTensorPow (ptmul)

variable {K E H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {P : K →L[ℂ] K} {j : K → E}

/-- Bounded operators on a tensor power agree if they agree on the products of the vectors of a
family with dense span. `module: ultralocal-code.exists` -/
theorem ext_ptmul_of_dense {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E)) {n : ℕ}
    {S T : HilbertTensorPow E n →L[ℂ] F}
    (h : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      S (ptmul fun i ↦ j (f i)) = T (ptmul fun i ↦ j (f i))) : S = T := by
  let g : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ E) (HilbertTensorPow E n) :=
    { toFun := ptmul
      map_update_add' := fun x i y z ↦ by convert HilbertTensorPow.ptmul_update_add x i y z
      map_update_smul' := fun x i c y ↦ by convert HilbertTensorPow.ptmul_update_smul x i c y
      cont := HilbertTensorPow.continuous_ptmul }
  refine HilbertTensorPow.ext_ptmul (g.mem_of_dense_span (fun _ ↦ hj)
    (P := LinearMap.eqLocus S.toLinearMap T.toLinearMap)
    (isClosed_eq S.continuous T.continuous) fun x hx ↦ ?_)
  choose f hf hx using hx
  obtain rfl : (fun i ↦ j (f i)) = x := funext hx
  exact h f hf

variable {n : ℕ} [NeZero n] {V : HilbertTensorPow E n ≃ₗᵢ[ℂ] H}

/-- A Hilbert basis of one factor gives a Hilbert basis of words over the ring of bins.
`module: ultralocal-code.exists` -/
theorem exists_wordBasis {β : Type*} [CompleteSpace H] (V : HilbertTensorPow E n ≃ₗᵢ[ℂ] H)
    (ε : HilbertBasis β ℂ E) :
    ∃ b : HilbertBasis (ZMod n → β) ℂ H,
      ∀ w, b w = V (ptmul fun i ↦ ε (w (ZMod.finEquiv n i))) := by
  let σ : (ZMod n → β) ≃ (Fin n → β) := (ZMod.finEquiv n).toEquiv.symm.arrowCongr (.refl β)
  let v (w : ZMod n → β) : H := V (ε.tensorPow n (σ w))
  have hv : Orthonormal ℂ v :=
    ((ε.tensorPow n).orthonormal.comp σ σ.injective).comp_linearIsometryEquiv V
  have hr : range v = V '' range (ε.tensorPow n) := by
    rw [← range_comp, ← σ.surjective.range_comp]
    rfl
  have hd : ⊤ ≤ (Submodule.span ℂ (range v)).topologicalClosure := by
    have h := V.surjective.denseRange.dense_image V.continuous
      (Submodule.dense_iff_topologicalClosure_eq_top.2 (ε.tensorPow n).dense_span)
    rw [top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top, hr]
    refine h.mono ?_
    rw [← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_coe, Submodule.span_image,
      Submodule.map_coe]
  refine ⟨.mk hv hd, fun w ↦ ?_⟩
  rw [HilbertBasis.coe_mk]
  simp only [v, HilbertBasis.tensorPow_apply]
  rfl

/-- The unitary that acts on the exponential vectors as the translation by one bin is the shift of
the bins. `module: ultralocal-code.exists` -/
theorem isBinShift_of_exp {β : Type*} [CompleteSpace K] [CompleteSpace H]
    (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E))
    {u : ℝ → unitary (K →L[ℂ] K)}
    (hadd : ∀ x y f, (u (x + y) : K →L[ℂ] K) f = (u x : K →L[ℂ] K) ((u y : K →L[ℂ] K) f))
    (hone : u 1 = 1) {S : H →L[ℂ] H}
    (hS : ∀ f, S (e f) = e ((u (1 / n) : K →L[ℂ] K) f))
    (hV : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      V (ptmul fun i ↦ j (f i)) = e (∑ i : Fin n, (u ((i : ℕ) / n) : K →L[ℂ] K) (f i)))
    {ε : HilbertBasis β ℂ E} {b : HilbertBasis (ZMod n → β) ℂ H}
    (hb : ∀ w, b w = V (ptmul fun i ↦ ε (w (ZMod.finEquiv n i)))) : IsBinShift b S := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hzero (f : K) : (u 0 : K →L[ℂ] K) f = f := by
    simpa [hone] using (hadd 1 0 f).symm
  have hu (i : Fin n) (f : K) : (u (1 / n) : K →L[ℂ] K) ((u ((i : ℕ) / n) : K →L[ℂ] K) f) =
      (u ((finRotate n i : ℕ) / n) : K →L[ℂ] K) f := by
    rw [← hadd, val_finRotate, ← add_div]
    rcases (Nat.succ_le_of_lt i.isLt).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.cast_succ, add_comm]
    · rw [show (i : ℕ) + 1 = n from h, Nat.mod_self, Nat.cast_zero, zero_div, hzero,
        show 1 + ((i : ℕ) : ℝ) = n by rw [add_comm]; exact_mod_cast h, div_self hn₀, hone]
      rfl
  have key : S ∘L (V.toContinuousLinearEquiv : HilbertTensorPow E n →L[ℂ] H) =
      (V.toContinuousLinearEquiv : HilbertTensorPow E n →L[ℂ] H) ∘L
        (HilbertTensorPow.permUnitary
          (finRotate n)).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ext_ptmul_of_dense hj fun f hf ↦ ?_
    change S (V (ptmul _)) = V (HilbertTensorPow.permUnitary (finRotate n) (ptmul _))
    rw [HilbertTensorPow.permUnitary_ptmul, hV f hf, hS]
    refine Eq.trans ?_ (hV (f ∘ (finRotate n).symm) fun i ↦ hf _).symm
    rw [map_sum, ← Equiv.sum_comp (finRotate n) fun i : Fin n ↦
      (u ((i : ℕ) / n) : K →L[ℂ] K) ((f ∘ (finRotate n).symm) i)]
    exact congrArg e (Finset.sum_congr rfl fun i _ ↦ by
      rw [hu, Function.comp_apply, Equiv.symm_apply_apply])
  intro w
  have h := congr($key (ptmul fun i ↦ ε (w (ZMod.finEquiv n i))))
  change S (V _) = V (HilbertTensorPow.permUnitary (finRotate n) _) at h
  rw [hb, h, hb, HilbertTensorPow.permUnitary_ptmul]
  congr 2
  funext i
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply, finEquiv_finRotate, add_sub_cancel_right]

end CftAnyons
