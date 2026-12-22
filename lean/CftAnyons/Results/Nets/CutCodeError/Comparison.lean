/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.OrthogonalFamilySmul
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.SpreadIsometry
import CftAnyons.Results.Nets.WordFibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the codes of a sector at two stages

An operator that refines the fibres of the configurations of the cuts takes the code of a sector at
stage `k` to its code at stage `k + 1` up to the largest cost of moving the cuts by one coarse grid
step.

Both codes are sums over the old cuts on the fine grid and the new cuts, with vectors in pairwise
orthogonal fibres. In the refined code the old cuts have moved from a parent place to a child place.
The squares of the weights add up to one, so the error is at most the largest cost of such a move.
Nothing is used of the representation, and the cost of a move is a hypothesis. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace
open HilbertTensorPow

/-! ### Reindexing -/

/-- Every configuration of twice as many labels is the interleaving of exactly one pair. -/
private theorem interleave_bijective {α : Type*} {N : ℕ} :
    Function.Bijective fun p : (Fin N → α) × (Fin N → α) ↦ interleave p.1 p.2 := by
  refine ⟨fun p p' h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
    fun z ↦ ⟨(z ∘ evenLabel, z ∘ oddLabel), funext fun l ↦ ?_⟩⟩
  · simpa using congrFun h (evenLabel i)
  · simpa using congrFun h (oddLabel i)
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l <;> simp

/-- Every configuration on the fine grid is the configuration of children of exactly one coarse
configuration with a choice of one child for each label. -/
private theorem children_bijective {N n n' g g' M : ℕ} [NeZero n] [NeZero n'] [NeZero M]
    (hn : n' = 2 * n) (hg : 2 * g' = M * g) :
    Function.Bijective fun p : (Fin N → ZMod n × Fin g) × (Fin N → Fin M) ↦
      fun i ↦ childPlace n' hg (p.1 i) (p.2 i) :=
  ((childPlace_bijective hn hg).comp_left (α := Fin N)).comp
    (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ ZMod n × Fin g) fun _ ↦ Fin M).symm.bijective

/-- A child is within one coarse grid step of its parent. -/
private theorem norm_gridPoint_childPlace_sub_le {n n' g g' M : ℕ} [NeZero n] [NeZero n']
    (hn : n' = 2 * n) (hg : 2 * g' = M * g) (hg' : 0 < g') (p : ZMod n × Fin g) (c : Fin M) :
    ‖gridPoint (childPlace n' hg p c) - gridPoint p‖ ≤ 1 / (n * g : ℕ) := by
  have hL : ((n' * g' : ℕ) : ℝ) = M * (n * g : ℕ) := by
    rw [hn, mul_right_comm, hg]; push_cast; ring
  have hpos : (0 : ℝ) < (n' * g' : ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos n') hg'
  have hM : (0 : ℝ) < M := by exact_mod_cast Fin.pos c
  have hng : (0 : ℝ) < (n * g : ℕ) := pos_of_mul_pos_right (hL ▸ hpos) hM.le
  rw [gridPoint_childPlace hn hg, add_sub_cancel_left]
  calc ‖((c.val / (n' * g') : ℝ) : UnitAddCircle)‖ ≤ |(c.val / (n' * g') : ℝ)| :=
        QuotientAddGroup.norm_mk_le_norm
    _ = c.val / (M * (n * g : ℕ)) := by rw [abs_of_nonneg (by positivity), ← hL, Nat.cast_mul]
    _ ≤ M / (M * (n * g : ℕ)) := by gcongr; exact c.isLt.le
    _ = 1 / (n * g : ℕ) := by field_simp

/-! ### The weights of the new cuts -/

section weight

variable {N n g : ℕ} [NeZero N] [NeZero n]

/-- The weight of the new cuts `y` if the old cuts are at `x`: the product of the hats around the
middles of the cells of `x`. -/
private noncomputable def newWeight (ε : ℝ) (x y : Fin N → ZMod n × Fin g) : ℝ :=
  ∏ i, hatAmplitude ε (gridPoint (y i) - gridPoint (x i) -
    ((‖gridPoint (x (i + 1)) - gridPoint (x i)‖ / 2 : ℝ) : UnitAddCircle))

/-- The squares of the weights add up to the number of configurations of the new cuts. -/
private theorem sum_newWeight_sq {q : ℕ} (hq : 0 < q) (hg : 0 < g) (j : ℕ)
    (hL : 64 * q * 4 ^ j ∣ n * g) (x : Fin N → ZMod n × Fin g) :
    ∑ y, newWeight (cutJitter q j) x y ^ 2 = ((n * g : ℕ) : ℝ) ^ N := by
  simp_rw [newWeight, ← Finset.prod_pow, sub_sub, sub_eq_add_neg (gridPoint _)]
  rw [← Fintype.prod_sum fun i p ↦ hatAmplitude (cutJitter q j) (gridPoint p + -(gridPoint (x i) +
    ((‖gridPoint (x (i + 1)) + -gridPoint (x i)‖ / 2 : ℝ) : UnitAddCircle))) ^ 2]
  simp [sum_hatAmplitude_gridPoint_sq hq hg j hL]

/-- With the factor of the finer code the squares of all weights add up to one. -/
private theorem sum_sum_newWeight_sq {q : ℕ} (hq : 0 < q) (hg : 0 < g) (j : ℕ)
    (hL : 64 * q * 4 ^ j ∣ n * g) :
    ∑ x : Fin N → ZMod n × Fin g, ∑ y,
      ((((n * g : ℕ) : ℝ) ^ N)⁻¹ * newWeight (cutJitter q j) x y) ^ 2 = 1 := by
  have h : (((n * g : ℕ) : ℝ) ^ N) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.mul_pos (NeZero.pos n) hg).ne')
  simp_rw [mul_pow, ← Finset.mul_sum, sum_newWeight_sq hq hg j hL]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, ZMod.card,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  field_simp

end weight

/-! ### Orthogonal fibres -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sum of moving fibres at different configurations, with weights whose squares add up to one,
has at most the largest norm of the vectors. -/
private theorem norm_sum_movingFibre_le {𝒟 J σ : Type*} [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] [Fintype σ] {N n g : ℕ} [NeZero n]
    (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) {z : σ → Fin N → ZMod n × Fin g}
    (hz : Function.Injective z) {a : σ → ℝ} (ha : ∑ s, a s ^ 2 = 1)
    {v : σ → HilbertTensorPow H N} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ s, ‖v s‖ ≤ C) :
    ‖∑ s, (a s : ℂ) • movingFibre r b B (z s) (v s)‖ ≤ C := by
  have hV : OrthogonalFamily ℂ (fun _ ↦ HilbertTensorPow H N) (wordFibre b B) :=
    fun _ _ h ξ η ↦ inner_wordFibre b B h ξ η
  have := (hV.comp hz).norm_sum_smul_le Finset.univ (fun s ↦ (a s : ℂ))
    (v := fun s ↦ placeAll (fun l ↦ (r (-gridPoint (z s l))).val) (v s)) hC fun s _ ↦ by
      rw [← (wordFibre b B (z s)).norm_map, ← movingFibre_apply, norm_movingFibre_apply]
      exact hv s
  simpa [ha, movingFibre_apply] using this

/-- Two steps to the same finer configuration differ in norm as the moves do. -/
private theorem norm_cutStep_sub {N : ℕ} [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H))
    (ω : H) (hω : ‖ω‖ = 1) (x x' : Fin N → UnitAddCircle) (z : Fin (2 * N) → UnitAddCircle)
    (ζ ζ' : HilbertTensorPow H N) :
    ‖cutStep W W' S ω hω x z ζ - cutStep W W' S ω hω x' z ζ'‖ =
      ‖(moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i))).val ζ -
        (moveGates (fun i ↦ W (x' i)) fun i ↦ W' (z (evenLabel i))).val ζ'‖ := by
  rw [cutStep_apply, cutStep_apply, ← map_sub, ← map_sub]
  exact ((Unitary.linearIsometryEquiv _).norm_map _).trans ((fillSlots evenLabel ω hω).norm_map _)

section sector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
  {J 𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
  {n n' g g' M : ℕ} [NeZero n] [NeZero n'] (b : HilbertBasis J ℂ H)

/-! ### The two codes as sums over the old and the new cuts -/

/-- One term of both codes: the step from the cuts `x` to the old places `x'` and the new places
`y`, written into the words. -/
private noncomputable def MovingVacuumData.codeTerm (D : MovingVacuumData A R) (k : ℕ)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * cutCount D.m k)) g' J) ℂ 𝒟')
    (x : Fin (cutCount D.m k) → UnitAddCircle) (x' y : Fin (cutCount D.m k) → ZMod n' × Fin g') :
    HilbertTensorPow H (cutCount D.m k) →L[ℂ] 𝒟' :=
  movingFibre D.rotation.onCircle b B' (interleave x' y) ∘L
    cutStep (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm x fun l ↦ gridPoint (interleave x' y l)

namespace MovingSectorData

variable {D : MovingVacuumData A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  (E : MovingSectorData D π) (k : ℕ)

/-- The finer code as a sum over the old and the new cuts. -/
private theorem cutCode_succ_apply
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * cutCount D.m k)) g' J) ℂ 𝒟') (η : K) :
    E.cutCode (k + 1) b B' η = ∑ x', ∑ y,
      (((((n' * g' : ℕ) : ℝ) ^ cutCount D.m k)⁻¹ *
        newWeight (cutJitter D.q (k + 1)) x' y : ℝ) : ℂ) •
        D.codeTerm b k B' (fun i ↦ gridPoint (x' i)) x' y
          ((cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x' i)) : ℂ) •
            E.movingSector k (fun i ↦ gridPoint (x' i)) η) := by
  rw [← Fintype.sum_prod_type']
  refine (E.cutCode_apply (k + 1) b B' η).trans
    (Fintype.sum_bijective _ interleave_bijective _ _ fun p ↦ ?_).symm
  have he : (fun l ↦ gridPoint (interleave p.1 p.2 l)) ∘ evenLabel = fun i ↦ gridPoint (p.1 i) :=
    funext fun i ↦ by simp
  have hs : (√(n' * g' : ℝ) ^ cutCount D.m (k + 1)) = ((n' * g' : ℕ) : ℝ) ^ cutCount D.m k := by
    rw [cutCount, pow_mul, Real.sq_sqrt (by positivity), Nat.cast_mul]
  have hF : cutLaw D.ξ (cutJitter D.q) (k + 1) (fun l ↦ gridPoint (interleave p.1 p.2 l)) =
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (p.1 i)) *
        newWeight (cutJitter D.q (k + 1)) p.1 p.2 :=
    congrArg₂ (· * ·) (congrArg (cutLaw D.ξ (cutJitter D.q) k) he)
      (Finset.prod_congr rfl fun i _ ↦ by simp only [interleave_evenLabel, interleave_oddLabel])
  have hJ : E.movingSector (k + 1) (fun l ↦ gridPoint (interleave p.1 p.2 l)) η =
      cutStep (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm (fun i ↦ gridPoint (p.1 i))
        (fun l ↦ gridPoint (interleave p.1 p.2 l))
        (E.movingSector k (fun i ↦ gridPoint (p.1 i)) η) := by
    rw [← he]; exact E.movingSector_succ_apply k _ η
  rw [hs, hF, hJ, map_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- The image of the coarser code under a refinement as a sum over the old and the new cuts. -/
private theorem apply_cutCode {hg : 2 * g' = M * g} (hn : n' = 2 * n)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * cutCount D.m k)) g' J) ℂ 𝒟')
    {V : 𝒟 →L[ℂ] 𝒟'} (hV : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg
          B B' x V) (η : K) :
    V (E.cutCode k b B η) = ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      ∑ c : Fin (cutCount D.m k) → Fin M, ∑ y,
        (((((n' * g' : ℕ) : ℝ) ^ cutCount D.m k)⁻¹ *
          newWeight (cutJitter D.q (k + 1)) (fun i ↦ childPlace n' hg (x i) (c i)) y : ℝ) : ℂ) •
          D.codeTerm b k B' (fun i ↦ gridPoint (x i)) (fun i ↦ childPlace n' hg (x i) (c i)) y
            ((cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℂ) •
              E.movingSector k (fun i ↦ gridPoint (x i)) η) := by
  rw [cutCode_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hF : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) = 0
  · simp [hF]
  have hL : (M * (n' * g') : ℝ) * (n * g) = (n' * g') ^ 2 := by
    have : (2 * g' : ℝ) = M * g := by exact_mod_cast hg
    rw [hn]; push_cast
    linear_combination (-(2 * n ^ 2 * g') : ℝ) * this
  have hs : (√(n * g : ℝ) ^ cutCount D.m k)⁻¹ * (√(M * (n' * g') : ℝ) ^ cutCount D.m k)⁻¹ =
      (((n' * g' : ℕ) : ℝ) ^ cutCount D.m k)⁻¹ := by
    rw [← mul_inv, ← mul_pow, mul_comm (√_), ← Real.sqrt_mul (by positivity), hL,
      Real.sqrt_sq (by positivity), Nat.cast_mul]
  rw [map_smul, hV x hF, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← hs, map_smul, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [newWeight]
  push_cast
  ring

/-! ### The error -/

/-- If moving the cuts to their children costs at most `C` on the vector `η`, the refined code and
the finer code differ by at most `C` on `η`. -/
private theorem norm_refinement_apply_sub_le {hg : 2 * g' = M * g} (hn : n' = 2 * n) (hg' : 0 < g')
    (hL : 64 * D.q * 4 ^ (k + 1) ∣ n' * g')
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * cutCount D.m k)) g' J) ℂ 𝒟')
    {V : 𝒟 →L[ℂ] 𝒟'} (hV : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg
          B B' x V) (η : K) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ 1 / (n * g : ℕ)) →
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val (E.movingSector k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x' η)‖ ≤ C) :
    ‖V (E.cutCode k b B η) - E.cutCode (k + 1) b B' η‖ ≤ C := by
  have : NeZero M := ⟨by rintro rfl; omega⟩
  have hbij := children_bijective (N := cutCount D.m k) hn hg
  rw [E.apply_cutCode b k hn B B' hV, E.cutCode_succ_apply,
    ← Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hinj := interleave_bijective.injective.comp
    (hbij.injective.prodMap (Function.injective_id (α := Fin (cutCount D.m k) → ZMod n' × Fin g')))
  have hsum := sum_sum_newWeight_sq (N := cutCount D.m k) D.q_pos hg' (k + 1) hL
  rw [← Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl, ← Fintype.sum_prod_type'] at hsum
  simp_rw [MovingVacuumData.codeTerm, ContinuousLinearMap.comp_apply, ← map_sub]
  refine norm_sum_movingFibre_le D.rotation.onCircle b B' hinj hsum hC fun s ↦ ?_
  rw [norm_cutStep_sub, map_smul, map_smul]
  simp only [interleave_evenLabel]
  exact h _ _ fun i ↦ norm_gridPoint_childPlace_sub_le hn hg hg' _ _

/-- If moving the cuts by at most `h` costs at most `δ` in norm, and one step of the coarse grid is
at most `h`, then every operator that refines the fibres of the configurations of nonzero amplitude
takes the code of the sector at stage `k` to that of stage `k + 1` up to the error `δ` in norm.
Auxiliary to `module: cut-code-error.error` and `module: sector-cut-code.error`. -/
theorem norm_comp_cutCode_sub_le {hg : 2 * g' = M * g} (hn : n' = 2 * n) (hg' : 0 < g')
    (hL : 64 * D.q * 4 ^ (k + 1) ∣ n' * g')
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount D.m (k + 1))) g' J) ℂ 𝒟')
    {V : 𝒟 →L[ℂ] 𝒟'} (hV : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg
          B B' x V) {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 1 / (n * g : ℕ) ≤ h)
    (hdef : ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val (E.movingSector k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x' η)‖ ≤ δ * ‖η‖) :
    ‖V ∘L E.cutCode k b B - E.cutCode (k + 1) b B'‖ ≤ δ :=
  ContinuousLinearMap.opNorm_le_bound _ hδ fun η ↦
    E.norm_refinement_apply_sub_le b k hn hg' hL B B' hV η (by positivity) fun x x' hx ↦
      hdef x x' (fun i ↦ (hx i).trans hh) η

end MovingSectorData

end sector

end CftAnyons
