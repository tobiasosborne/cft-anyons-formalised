/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutCode
public import CftAnyons.Results.Nets.CutCircuit
import CftAnyons.Results.Nets.CutRefinement.Frames
import CftAnyons.Results.Nets.CutRefinement.Rule
import CftAnyons.Results.Nets.SpreadIsometry

/-! # One circuit refines every configuration of cuts

The refinement of the cuts on a grid is one brickwork circuit of depth 8 over the bins. It creates
the new cuts near the middles of the cells, moves the old cuts and inserts the new ones. Each gate
acts in the frames of the places of its two labels, which it finds in the words. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

section gates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two-slot gate `T` between the frames at the points `s, t` and those at `s', t'`. -/
private noncomputable def framedGate (r : UnitAddCircle → unitary (H →L[ℂ] H))
    (T : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) (s t s' t' : UnitAddCircle) :
    unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  ⟨HilbertTensor.map (r (-s')).val (r (-t')).val, HilbertTensor.map_mem_unitary (r _).2 (r _).2⟩ *
    T * star ⟨HilbertTensor.map (r (-s)).val (r (-t)).val,
      HilbertTensor.map_mem_unitary (r _).2 (r _).2⟩

private theorem framedGate_mul (r : UnitAddCircle → unitary (H →L[ℂ] H))
    (T : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) (s t s' t' : UnitAddCircle) :
    (framedGate r T s t s' t').val * HilbertTensor.map (r (-s)).val (r (-t)).val =
      HilbertTensor.map (r (-s')).val (r (-t')).val * T.val := by
  have h : star (HilbertTensor.map (r (-s)).val (r (-t)).val) *
      HilbertTensor.map (r (-s)).val (r (-t)).val = 1 :=
    Unitary.star_mul_self_of_mem (HilbertTensor.map_mem_unitary (r _).2 (r _).2)
  change _ * _ * star (HilbertTensor.map (r (-s)).val (r (-t)).val) * _ = _
  rw [mul_assoc, h, mul_one]

end gates

/-- **One circuit refines every configuration of cuts.** There is one circuit of depth 8 and range 4
over the bins that takes the moving fibre at every configuration in the support of the law of the
cuts to the sum over its child places and the places of the new cuts, by the step of the moving
vacuum. `module: cut-refinement.exists` -/
theorem exists_cutCircuit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m : ℕ} [NeZero m] (hm : Even m) {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {n n' g g' M : ℕ} [NeZero n] [NeZero n'] (hn : Even n) (hnk : n ≤ 8 * 2 ^ k)
    (hn' : n' = 2 * n) (hg' : 0 < g') (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g)
    (hL' : 64 * q * 4 ^ (k + 1) ∣ n' * g') (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H))
    {ω : H} (hω : ‖ω‖ = 1) (r : UnitAddCircle → unitary (H →L[ℂ] H)) (hrω : ∀ t, (r t).val ω = ω)
    {J 𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    (b : HilbertBasis J ℂ H) {j₀ : J} (hb : b j₀ = ω)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount m (k + 1))) g' J) ℂ 𝒟') :
    ∃ C : BinCircuit n n' hn' B B' 8 4, ∀ x : Fin (cutCount m k) → ZMod n × Fin g,
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
        IsCutRefinement W W' S ω hω r (cutJitter q (k + 1)) b hg B B' x C.op := by
  subst hb
  have hM : NeZero M := ⟨by rintro rfl; omega⟩
  have hN : Even (cutCount m k) := by
    rw [cutCount_eq]
    exact hm.mul_left _
  have hi (i : Fin (cutCount m k)) : i - 1 ≠ i := fun h ↦ by
    have h₁ := Fin.one_eq_zero_iff.1 (sub_eq_self.1 h)
    rw [h₁] at hN
    exact Nat.not_even_one hN
  -- The coarse place under a fine one.
  let π : ZMod n' × Fin g' → ZMod n × Fin g := fun p ↦
    ((Equiv.ofBijective _ (childPlace_bijective hn' hg)).symm p).1
  have hπ (p : ZMod n × Fin g) (c : Fin M) : π (childPlace n' hg p c) = p :=
    congrArg Prod.fst ((Equiv.ofBijective _ (childPlace_bijective hn' hg)).symm_apply_apply (p, c))
  -- The gates of the even cuts turn from the frames of the coarse places to those of the fine ones.
  let f (i : Fin (cutCount m k)) (p : ZMod n' × Fin g') : UnitAddCircle :=
    if i.val % 2 = 0 then gridPoint (π p) else gridPoint p
  obtain ⟨C, hC⟩ := exists_binCircuit_of_creationRule hN hi hn hn' hg b j₀ B B'
    (isCreationRule_hatAmplitude hq hn hn' hg' k hL')
    (fun i p p' ↦ framedGate r (transitionGate (W (gridPoint (π p'))) (W' (gridPoint p')))
      (f i p) (f i p') (gridPoint p) (gridPoint p'))
    (fun _ p y ↦ framedGate r (transitionGate (S (gridPoint y)) (W' (gridPoint y)))
      (gridPoint p) (gridPoint y) (gridPoint p) (gridPoint y))
  refine ⟨C, fun x hx ζ ↦ ?_⟩
  refine (hC x (fun c i ↦
    exists_gridPoint_childPlace_eq_add h₀ hq hge hlt k hnk hn' hg' hg hL hx c i) _).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only
  congr 1
  · rw [Real.sqrt_mul (Nat.cast_nonneg M), mul_pow, mul_inv]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [inv_pow, mul_assoc]
  · let x' := fun i ↦ childPlace n' hg (x i) (c i)
    have hr : (interleave (fun l ↦ (r (-gridPoint (x' l))).val)
        fun l ↦ (r (-gridPoint (y l))).val) = fun l ↦ (r (-gridPoint (interleave x' y l))).val := by
      funext l
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l <;> simp
    refine congrArg (wordFibre b B' (interleave x' y)) ((prod_framed_gates hN hi
      (fun l ↦ (r (-gridPoint (x l))).2) (fun l ↦ (r (-gridPoint (x' l))).2)
      (fun l ↦ (r (-gridPoint (y l))).2) hω (fun _ ↦ hrω _) (fun i ↦ W (gridPoint (x i)))
      (fun i ↦ W' (gridPoint (interleave x' y (evenLabel i))))
      (fun i ↦ S (gridPoint (interleave x' y (oddLabel i))))
      (fun i ↦ W' (gridPoint (interleave x' y (oddLabel i)))) (fun i h ↦ ?_) (fun i h ↦ ?_)
      (fun i ↦ ?_) ζ).trans (congrArg (fun w ↦ placeAll w _) hr))
    · simp only [f, h, x', hπ, ite_true, interleave_evenLabel]
      exact framedGate_mul ..
    · simp only [f, h, x', hπ, one_ne_zero, ite_false, interleave_evenLabel]
      exact framedGate_mul ..
    · simp only [interleave_oddLabel]
      exact framedGate_mul ..

end CftAnyons
