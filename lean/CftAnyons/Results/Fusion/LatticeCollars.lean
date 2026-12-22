/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.StageAlgebra
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# Later stages stay in a slightly larger arc

A refinement step enlarges a run of whole groups by a bounded number of groups of the next stage.
The group count doubles at every step, so the enlargements of all later stages add up to a multiple
of one cell. Hence an observable of an arc `I` stays in the algebra of every arc `J` that contains
the closure of `I`, from some stage on and at all later stages.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Eventual angular locality, for star homomorphisms `α k` that enlarge every run of whole groups
by at most `depth * (width - 1)` groups of the next stage at each end. A sequence `x` with
`x (l + 1) = α l (x l)` is the orbit of `x k` under the composites.
`module: lattice-collars.eventually` -/
theorem exists_latticeCollar (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n s : ℕ → ℕ}
    [∀ k, NeZero (n k)] [∀ k, NeZero (s k)] (hn : ∀ k, n (k + 1) = 2 * n k) (depth width : ℕ)
    (α : ∀ k, StageAlgebra C Y (n k * s k) →⋆ₐ[ℂ] StageAlgebra C Y (n (k + 1) * s (k + 1)))
    (hα : ∀ (i k : ℕ) (j : ℤ), 0 < k →
      ∀ (hL : s (i + 1) * (2 * k + 2 * (depth * (width - 1))) < n (i + 1) * s (i + 1))
        (hold : s i * k + (n i * s i - s i * k) = n i * s i),
      ∀ a ∈ stageArc Y Y' hold (((s i : ℤ) * j : ℤ) : ZMod (n i * s i)),
        α i a ∈ stageArc Y Y' (Nat.add_sub_of_le hL.le)
          (((s (i + 1) : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) :
            ZMod (n (i + 1) * s (i + 1)))) {I J : ProperArc} (hIJ : I.CompactlyInside J) :
    ∃ k₀, ∀ k ≥ k₀, ∀ x : ∀ l, StageAlgebra C Y (n l * s l), x k ∈ latticeArc Y Y' (n k * s k) I →
      (∀ l ≥ k, x (l + 1) = α l (x l)) → ∀ l ≥ k, x l ∈ latticeArc Y Y' (n l * s l) J := by
  obtain ⟨a, a', b', b, haa', hab', hbb', hba, hI, hJ⟩ := hIJ.exists_turns
  generalize hd : depth * (width - 1) = d at hα
  have hpow (k : ℕ) : 2 ^ k ≤ n k := by
    induction k with
    | zero => exact NeZero.pos (n 0)
    | succ k ih => rw [hn, pow_succ]; omega
  -- the group count beats the rounding and the collars of all later stages
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀,
      a < a' - (1 + d) / (n k : ℝ) ∧ b' + (1 + d) / (n k : ℝ) < b := by
    have ht : Tendsto (fun k ↦ (1 + d) / (n k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto n atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le.trans (hpow k)) tendsto_id
      exact (tendsto_natCast_atTop_atTop.comp h1).const_div_atTop _
    obtain ⟨k₀, h⟩ := eventually_atTop.1 (ht.eventually
      (gt_mem_nhds (lt_min (sub_pos.2 haa') (sub_pos.2 hbb'))))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have := lt_min_iff.1 (h k hk)
    constructor <;> linarith [this.1, this.2]
  refine ⟨k₀, fun k hk x hxk hx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := hk₀ k hk
  have hnpos (l : ℕ) : (0 : ℝ) < n l := by exact_mod_cast NeZero.pos (n l)
  have hspos (l : ℕ) : (0 : ℝ) < s l := by exact_mod_cast NeZero.pos (s l)
  -- the arc of a run of whole groups
  have hcell (l : ℕ) (p : ℤ) (K : ℕ) (h0 : 0 < s l * K) (h1 : s l * K < n l * s l) :
      (cellArc (n l * s l) (s l * K) (((s l : ℤ) * p : ℤ) : ZMod (n l * s l)) h0 h1 :
        Set (OnePoint ℝ)) = circleTurnPoint '' Ioo ((p : ℝ) / n l) (((p : ℝ) + K) / n l) := by
    have hs := (hspos l).ne'
    have hn := (hnpos l).ne'
    rw [coe_cellArc_intCast']
    congr 2
    · push_cast; field_simp
    · push_cast; field_simp
  -- the invariant: `(p - d) / n` and `(p + K + d) / n` do not change
  let A : ℝ := ((⌊(n k : ℝ) * a'⌋ : ℝ) - d) / n k
  let B : ℝ := ((⌈(n k : ℝ) * b'⌉ : ℝ) + d) / n k
  have hAa : a < A := by
    refine hA.trans_le ((le_div_iff₀ (hnpos k)).2 ?_)
    rw [sub_mul, div_mul_cancel₀ _ (hnpos k).ne']
    linarith [Int.lt_floor_add_one ((n k : ℝ) * a')]
  have hBb : B < b := by
    refine lt_of_le_of_lt ((div_le_iff₀ (hnpos k)).2 ?_) hB
    rw [add_mul, div_mul_cancel₀ _ (hnpos k).ne']
    linarith [Int.ceil_lt_add_one ((n k : ℝ) * b')]
  have hprop (l : ℕ) (p : ℤ) (K : ℕ) (h1 : ((p : ℝ) - d) / n l = A)
      (h2 : ((p : ℝ) + K + d) / n l = B) :
      a < (p : ℝ) / n l ∧ ((p : ℝ) + K) / n l < b ∧ s l * K < n l * s l := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have e1 : (p : ℝ) / n l = A + d / n l := by rw [← h1]; ring
    have e2 : ((p : ℝ) + K) / n l = B - d / n l := by rw [← h2]; ring
    have hdn : 0 ≤ (d : ℝ) / n l := div_nonneg hd0 (hnpos l).le
    have h3 : a < (p : ℝ) / n l := by linarith
    have h4 : ((p : ℝ) + K) / n l < b := by linarith
    refine ⟨h3, h4, ?_⟩
    have h5 : (K : ℝ) / n l < 1 := by
      have : ((p : ℝ) + K) / n l = (p : ℝ) / n l + K / n l := add_div _ _ _
      linarith
    have h6 : K < n l := by exact_mod_cast (div_lt_one (hnpos l)).1 h5
    rw [mul_comm (n l)]
    exact Nat.mul_lt_mul_of_pos_left h6 (NeZero.pos (s l))
  have key : ∀ l ≥ k, ∃ (p : ℤ) (K : ℕ) (_ : 0 < K)
      (h : s l * K + (n l * s l - s l * K) = n l * s l),
      ((p : ℝ) - d) / n l = A ∧ ((p : ℝ) + K + d) / n l = B ∧
      x l ∈ stageArc Y Y' h (((s l : ℤ) * p : ℤ) : ZMod (n l * s l)) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      have hfl : (⌊(n k : ℝ) * a'⌋ : ℝ) ≤ n k * a' := Int.floor_le _
      have hce : (n k : ℝ) * b' ≤ ⌈(n k : ℝ) * b'⌉ := Int.le_ceil _
      have hlt : ⌊(n k : ℝ) * a'⌋ < ⌈(n k : ℝ) * b'⌉ := by
        have : (n k : ℝ) * a' < n k * b' := mul_lt_mul_of_pos_left hab' (hnpos k)
        exact_mod_cast (hfl.trans_lt (this.trans_le hce))
      obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
      have hK0 : 0 < K := by omega
      have hKr : (⌊(n k : ℝ) * a'⌋ : ℝ) + K = ⌈(n k : ℝ) * b'⌉ := by
        have : ⌊(n k : ℝ) * a'⌋ + (K : ℤ) = ⌈(n k : ℝ) * b'⌉ := by omega
        exact_mod_cast this
      have h2 : ((⌊(n k : ℝ) * a'⌋ : ℝ) + K + d) / n k = B := by rw [hKr]
      have hp := hprop k _ K rfl h2
      refine ⟨⌊(n k : ℝ) * a'⌋, K, hK0, Nat.add_sub_of_le hp.2.2.le, rfl, h2, ?_⟩
      refine latticeArc_le_stageArc Y Y' _ _ (Nat.mul_pos (NeZero.pos (s k)) hK0) hp.2.2 ?_ hxk
      rw [← SetLike.coe_subset_coe, hcell, hI, hKr]
      exact image_mono (Ioo_subset_Ioo ((div_le_iff₀' (hnpos k)).2 hfl)
        ((le_div_iff₀' (hnpos k)).2 hce))
    | succ l hl ih =>
      obtain ⟨p, K, hK, h, h1, h2, hm⟩ := ih
      have hnl : (n (l + 1) : ℝ) = 2 * n l := by rw [hn]; push_cast; ring
      have h1' : (((2 * p - (d : ℤ) : ℤ) : ℝ) - d) / n (l + 1) = A := by
        rw [← h1, hnl]; push_cast; field_simp; ring
      have h2' : (((2 * p - (d : ℤ) : ℤ) : ℝ) + ((2 * K + 2 * d : ℕ) : ℝ) + d) / n (l + 1) = B := by
        rw [← h2, hnl]; push_cast; field_simp; ring
      have hL := (hprop (l + 1) _ _ h1' h2').2.2
      refine ⟨2 * p - (d : ℤ), 2 * K + 2 * d, by omega, Nat.add_sub_of_le hL.le, h1', h2', ?_⟩
      rw [hx l hl]
      exact hα l K p hK hL h _ hm
  intro l hl
  obtain ⟨p, K, hK, h, h1, h2, hm⟩ := key l hl
  obtain ⟨h3, h4, h5⟩ := hprop l p K h1 h2
  refine stageArc_le_latticeArc Y Y' h _ (Nat.mul_pos (NeZero.pos (s l)) hK) h5 ?_ hm
  rw [← SetLike.coe_subset_coe, hcell, hJ]
  exact image_mono (Ioo_subset_Ioo h3.le h4.le)

end CategoryTheory.Center
