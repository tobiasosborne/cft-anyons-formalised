/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.ForMathlib.FinRotatePow
import CftAnyons.ForMathlib.SpanClosureDense
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.BinSupportOfCommuting
import CftAnyons.Results.Nets.ExponentialCells
import CftAnyons.Results.Nets.ExponentialVectors
import CftAnyons.Results.Nets.RunCollar
import CftAnyons.Results.Nets.UltralocalCode.Cells
import CftAnyons.Results.Nets.UltralocalCode.MatrixUnits
import CftAnyons.Results.Nets.UltralocalCode.Refinement
import CftAnyons.Results.Nets.UltralocalCode.Words
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The ultralocal net has a cyclic vector code

On a ring of `n` cells the space of the ultralocal net is the `n`-th tensor power of the space of
one cell, by the exponential law. A Hilbert basis of the space of one cell gives a word basis of the
space of the net. In these bases the rotation by one cell is the shift of the bins, the identity is
a local refinement circuit without layers, and the algebra of a run of cells acts on the bins of the
run. So the net has a cyclic vector code whose encodings and circuits are the identity.

This code has no gates and no error. The net is not a conformal field theory: its arc algebras are
of type I, and the generator of its rotations has both signs. So the code says nothing about the
gates that a code of an interacting net needs.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace CftAnyons

open HilbertTensorPow (ptmul)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : TurnL2 → H} {u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2)} {n : ℕ} [NeZero n]

/-! ### The word basis of a ring -/

/-- The word basis of the ring of `n` cells: a copy `E` of the closed span of the exponential
vectors of the first cell with a countable Hilbert basis, the unitary of the exponential law, and
the basis of the product vectors. -/
private structure CellWords (e : TurnL2 → H) (u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2)) (n : ℕ)
    [NeZero n] (hn : 1 < n) where
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [innerProductSpace : InnerProductSpace ℂ E]
  [completeSpace : CompleteSpace E]
  j : TurnL2 → E
  dense_span : Dense (Submodule.span ℂ
    (j '' {f | arcProjection (cellArc n 1 0 one_pos hn) f = f}) : Set E)
  inner_apply : ∀ f g, arcProjection (cellArc n 1 0 one_pos hn) f = f →
    arcProjection (cellArc n 1 0 one_pos hn) g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ
  V : HilbertTensorPow E n ≃ₗᵢ[ℂ] H
  V_apply : ∀ f : Fin n → TurnL2, (∀ i, arcProjection (cellArc n 1 0 one_pos hn) (f i) = f i) →
    V (ptmul fun i ↦ j (f i)) =
      e (∑ i : Fin n, (u ((i : ℕ) / n) : TurnL2 →L[ℂ] TurnL2) (f i))
  β : Type
  countable : Countable β
  ε : HilbertBasis β ℂ E
  basis : HilbertBasis (ZMod n → β) ℂ H
  basis_apply : ∀ w, basis w = V (ptmul fun i ↦ ε (w (ZMod.finEquiv n i)))

attribute [local instance] CellWords.normedAddCommGroup CellWords.innerProductSpace
  CellWords.completeSpace

/-- The projection of a cell, with the cells numbered by `Fin n`. -/
private theorem arcProjection_cell_fin (hu : IsTurnTranslation u) (hn : 1 < n) (i : Fin n) :
    arcProjection (cellArc n 1 (i : ℕ) one_pos hn) =
      (u ((i : ℕ) / n) : TurnL2 →L[ℂ] TurnL2) * arcProjection (cellArc n 1 0 one_pos hn) *
        star (u ((i : ℕ) / n) : TurnL2 →L[ℂ] TurnL2) := by
  rw [hu.arcProjection_cell hn, ZMod.val_natCast_of_lt i.isLt]

private theorem nonempty_cellWords (he : IsExponential e) (hu : IsTurnTranslation u) (hn : 1 < n) :
    Nonempty (CellWords e u n hn) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have := he.separableSpace
  let S := Submodule.span ℂ (e '' {f | arcProjection (cellArc n 1 0 one_pos hn) f = f})
  obtain ⟨V, hV⟩ := he.exists_cells (isStarProjection_arcProjection _)
    (arcProjection_cell_fin hu hn) (fun i i' h ↦ arcProjection_cell_mul hn fun h' ↦ h <| by
      rwa [← finEquiv_eq_natCast, ← finEquiv_eq_natCast, EmbeddingLike.apply_eq_iff_eq] at h')
    (sum_arcProjection_cell hn)
  obtain ⟨β, ε, -⟩ := exists_hilbertBasis ℂ S.topologicalClosure
  obtain ⟨b, hb⟩ := exists_wordBasis V ε
  have hmem (f : TurnL2) (hf : arcProjection (cellArc n 1 0 one_pos hn) f = f) :
      e f ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Submodule.subset_span ⟨f, hf, rfl⟩)
  classical
  let j (f : TurnL2) : S.topologicalClosure :=
    if h : e f ∈ S.topologicalClosure then ⟨e f, h⟩ else 0
  have hj (f : TurnL2) (hf : arcProjection (cellArc n 1 0 one_pos hn) f = f) : (j f : H) = e f := by
    simp [j, hmem f hf]
  refine ⟨{ E := S.topologicalClosure
            j := j
            dense_span := ?_
            inner_apply := fun f g hf hg ↦ ?_
            V := V
            V_apply := fun f hf ↦ hV _ f hf fun i ↦ hj _ (hf i)
            β := β
            countable :=
              (ε.orthonormal.comp_linearIsometry S.topologicalClosure.subtypeₗᵢ).countable
            ε := ε
            basis := b
            basis_apply := hb }⟩
  · refine (Submodule.dense_span_preimage_topologicalClosure (R := ℂ) _).mono
      (Submodule.span_mono ?_)
    rintro x ⟨f, hf, hx⟩
    exact ⟨f, hf, Subtype.ext ((hj f hf).trans hx)⟩
  · rw [Submodule.coe_inner, hj f hf, hj g hg, he.inner_apply]

/-! ### The conditions on the code -/

namespace CellWords

variable {hn : 1 < n}

/-- The rotation by one cell is the shift of the bins. -/
private theorem isBinShift (W : CellWords e u n hn) (hu : IsTurnTranslation u) {S : H →L[ℂ] H}
    (hS : ∀ f, S (e f) = e ((u (1 / n) : TurnL2 →L[ℂ] TurnL2) f)) : IsBinShift W.basis S :=
  isBinShift_of_exp W.dense_span hu.add_apply hu.one_eq hS W.V_apply W.basis_apply

omit [CompleteSpace H] in
open scoped Classical in
/-- The matrix elements between the word bases of two successive rings. -/
private theorem exists_pairMatrix (W : CellWords e u n hn) (hu : IsTurnTranslation u) {m : ℕ}
    [NeZero m] {hm' : 1 < m} (W' : CellWords e u m hm') (hm : m = 2 * n) :
    ∃ d : W.β → W'.β × W'.β → ℂ,
      (∀ a a', HasSum (fun x ↦ starRingEnd ℂ (d a x) * d a' x) (if a = a' then 1 else 0)) ∧
      ∀ (w : ZMod n → W.β) (w' : ZMod m → W'.β), ⟪W'.basis w', W.basis w⟫_ℂ =
        ∏ p, d (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1)) := by
  refine CftAnyons.exists_pairMatrix hm W.dense_span W.inner_apply W'.inner_apply
    (isStarProjection_arcProjection _) hu.add_apply ?_ W.V_apply W'.V_apply W.basis_apply
    W'.basis_apply
  have h := hu.arcProjection_cell hm' 1
  rw [ZMod.val_one'' hm'.ne', Nat.cast_one] at h
  rw [arcProjection_cell_eq_add hn hm hm', h]

/-- An operator of the algebra of a run of cells is supported on the bins of the run. -/
private theorem isBinSupportedOn (W : CellWords e u n hn) {A : CircleNet H}
    (h : IsUltralocalNet e A) (hu : IsTurnTranslation u) {j : ZMod n} {r : ℕ} (hr : 0 < r)
    (hrn : r < n) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras (cellArc n r j hr hrn)) :
    IsBinSupportedOn W.basis (cyclicArc n r j : Set (ZMod n)) a := by
  classical
  refine isBinSupportedOn_of_commute fun i hi x y ↦ ?_
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv n).surjective i
  refine exists_matrixUnit (isStarProjection_arcProjection _) W.dense_span W.inner_apply
    (arcProjection_cell_fin hu hn) (sum_arcProjection_cell hn) W.V_apply W.basis_apply i
    (fun T hT ↦ ?_) x y
  rw [← h.algebras_eq, ← finEquiv_eq_natCast] at hT
  exact A.locality (disjoint_cellArc hn hr hrn hi).symm a ha T hT

end CellWords

/-! ### The code -/

/-- The ultralocal net, with unitaries `R x` that act on the exponential vectors as the translations
of the turn, has a cyclic vector code. In the code of the proof all encodings and all circuits are
the identity of the space of the net. It has no gates and no error, and all content is in the word
bases. The net is not a conformal field theory, and the code says nothing about the gates that a
code of an interacting net needs. `module: ultralocal-code.exists` -/
theorem IsUltralocalNet.nonempty_cyclicVectorCode {A : CircleNet H} (h : IsUltralocalNet e A)
    (hu : IsTurnTranslation u) {R : ℝ → unitary (H →L[ℂ] H)}
    (hRe : ∀ x f, (R x : H →L[ℂ] H) (e f) = e ((u x : TurnL2 →L[ℂ] TurnL2) f)) :
    Nonempty (CyclicVectorCode A R) := by
  have hn (k : ℕ) : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow k.succ_ne_zero
  have hs (k : ℕ) : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
  let W (k : ℕ) : CellWords e u (2 ^ (k + 1)) (hn k) :=
    (nonempty_cellWords h.isExponential hu (hn k)).some
  choose d hd hdW using fun k ↦ (W k).exists_pairMatrix hu (W (k + 1)) (hs k)
  exact ⟨{
    n := fun k ↦ 2 ^ (k + 1)
    n_succ := hs
    β := fun k ↦ (W k).β
    countable := fun k ↦ (W k).countable
    𝒟 := fun _ ↦ H
    basis := fun k ↦ (W k).basis
    shift := fun k ↦ R (1 / (2 ^ (k + 1) : ℕ))
    isBinShift := fun k ↦ (W k).isBinShift hu (hRe _)
    code := fun _ ↦ 1
    adjoint_comp_code := fun _ ↦ by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
      rfl
    shift_comp_code := fun _ ↦ rfl
    depth := 0
    width := 0
    circuit := fun k ↦
      { pair := fun _ ↦ d k
        hasSum_pair := fun _ ↦ hd k
        pairOp := 1
        inner_pairOp := hdW k
        layers := []
        length_layers_le := le_rfl
        pairwise_disjoint := by simp }
    summable := by simp [BinCircuit.op, ContinuousLinearMap.one_def]
    lift := fun _ _ _ a _ ↦ a
    eventually_isBinSupportedOn := fun I J hIJ a ↦ by
      have ht : Tendsto (fun k ↦ 2 ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
      filter_upwards [ht.eventually hIJ.eventually_exists_cellArc] with k hk
      obtain ⟨j, r, hr, hrn, hJ, hI⟩ := hk
      refine ⟨j, r, hr, hrn, hJ, (W k).isBinSupportedOn h hu hr hrn (A.algebras.monotone ?_ a.2)⟩
      intro q hq
      obtain ⟨t, rfl⟩ := circleTurnPoint_surjective q
      by_contra hqC
      have hpos : (0 : ℝ) < 2 / (2 ^ (k + 1) : ℕ) := by positivity
      exact disjoint_left.1 (hI t hqC) hq ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    norm_lift_le := fun _ _ _ _ _ ↦ le_rfl
    adjoint_lift := fun _ _ _ _ _ ↦ rfl
    tendsto_lift := fun _ _ _ a ↦ by simp [ContinuousLinearMap.one_def] }⟩

end CftAnyons
