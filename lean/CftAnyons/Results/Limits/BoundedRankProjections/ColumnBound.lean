/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.KaplanskyDensity
public import CftAnyons.Results.Limits.BoundedRankProjections.FiniteStage
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Column estimates on weak limits -/

@[expose] public section

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

omit [CompleteSpace H] in
private theorem norm_inner_apply_le {a : 𝓑} {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖⟪u, a v⟫_ℂ‖ ≤ ‖a‖ :=
  (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans <|
    by simpa only [one_mul, mul_one] using
      (le_opNorm a v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

private theorem sum_coeff_sq_le_of_common_stage
    (B : ℕ → StarSubalgebra ℂ 𝓑) (hB : Monotone B) (r : ℕ)
    (p : ℕ → 𝓑) (hp : ∀ n, HasRankLE (B n) r (p n))
    (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop) (x : 𝓑)
    (hx : ∀ u v, Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) F (𝓝 ⟪u, x v⟫_ℂ))
    {k : ℕ} (a : Fin k → 𝓑) {m : ℕ} (ha : ∀ i, a i ∈ B m)
    (h1 : ∑ i, star (a i) * a i ≤ 1)
    (u v : Fin k → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∑ i, ‖⟪u i, a i (x (v i))⟫_ℂ‖ ^ 2 ≤ r := by
  have hc := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    ((hx ((a i).adjoint (u i)) (v i)).norm.pow 2)
  simp only [adjoint_inner_left] at hc
  apply le_of_tendsto hc
  filter_upwards [hF (eventually_ge_atTop m)] with n hn
  calc
    _ ≤ ∑ i, ‖a i * p n‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_apply_le (a := a i * p n) (hu i) (hv i)) 2
    _ ≤ _ := HasRankLE.sum_norm_mul_sq_le (B n) r (p n) (hp n) a (fun i ↦ hB hn (ha i)) h1

private noncomputable def gram {k : ℕ} (a : Fin k → 𝓑) : 𝓑 :=
  ∑ i, star (a i) * a i

private theorem gram_nonneg {k : ℕ} (a : Fin k → 𝓑) : 0 ≤ gram a :=
  Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (a i)

private theorem gram_smul {k : ℕ} (a : Fin k → 𝓑) (s : ℝ) :
    gram (fun i ↦ s • a i) = (s * s) • gram a := by
  simp only [gram, star_smul, star_trivial, mul_smul_comm, smul_mul_assoc, smul_smul,
    Finset.smul_sum]

private noncomputable def normalized {k : ℕ} (a : Fin k → 𝓑) (i : Fin k) : 𝓑 :=
  (Real.sqrt (max 1 ‖gram a‖))⁻¹ • a i

private theorem normalized_bound {k : ℕ} (a : Fin k → 𝓑) : gram (normalized a) ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg (gram (normalized a))
    (gram_nonneg (normalized a))).mp
  have hs : 0 < max (1 : ℝ) ‖gram a‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [show normalized a = fun i ↦ (Real.sqrt (max 1 ‖gram a‖))⁻¹ • a i by rfl, gram_smul,
    norm_smul, Real.norm_of_nonneg (by positivity), ← pow_two, inv_pow, Real.sq_sqrt hs.le,
    ← div_eq_inv_mul]
  exact (div_le_one₀ hs).mpr (le_max_right _ _)

private theorem tendsto_normalized {k : ℕ} {a : Fin k → 𝓑} {d : ℕ → Fin k → 𝓑}
    (hd : ∀ i, Tendsto (fun n ↦ d n i) atTop (𝓝 (a i))) (ha : gram a ≤ 1) (i : Fin k) :
    Tendsto (fun n ↦ normalized (d n) i) atTop (𝓝 (a i)) := by
  have hg : Tendsto (fun n ↦ gram (d n)) atTop (𝓝 (gram a)) :=
    tendsto_finsetSum _ fun j _ ↦ ((continuous_star.tendsto _).comp (hd j)).mul (hd j)
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (gram_nonneg a)).mpr ha
  have hs : Tendsto (fun n ↦ max 1 ‖gram (d n)‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [max_eq_left hn] using (tendsto_const_nhds (x := (1 : ℝ))).max hg.norm
  have hs' := (Real.continuous_sqrt.tendsto _).comp hs
  have ht : Tendsto (fun n ↦ (Real.sqrt (max 1 ‖gram (d n)‖))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    exact (by simpa only [Function.comp_def, Real.sqrt_one, inv_one] using
      hs'.inv₀ (by simp))
  simpa only [normalized, one_smul] using ht.smul (hd i)

private theorem sum_coeff_sq_le_of_closure
    (B : ℕ → StarSubalgebra ℂ 𝓑) (hB : Monotone B) (r : ℕ)
    (p : ℕ → 𝓑) (hp : ∀ n, HasRankLE (B n) r (p n))
    (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop) (x : 𝓑)
    (hx : ∀ u v, Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) F (𝓝 ⟪u, x v⟫_ℂ))
    {k : ℕ} (a : Fin k → 𝓑) (ha : ∀ i, a i ∈ closure (⋃ n, (B n : Set 𝓑)))
    (h1 : gram a ≤ 1) (u v : Fin k → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∑ i, ‖⟪u i, a i (x (v i))⟫_ℂ‖ ^ 2 ≤ r := by
  choose d hdmem hdlim using fun i ↦ mem_closure_iff_seq_limit.mp (ha i)
  choose m hm using fun i n ↦ Set.mem_iUnion.mp (hdmem i n)
  have hl (i : Fin k) := tendsto_normalized (d := fun n i ↦ d i n) hdlim h1 i
  have hlim :
      Tendsto (fun n ↦ ∑ i, ‖⟪u i, normalized (fun j ↦ d j n) i (x (v i))⟫_ℂ‖ ^ 2)
        atTop (𝓝 (∑ i, ‖⟪u i, a i (x (v i))⟫_ℂ‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have he := (apply ℂ H (x (v i))).continuous.tendsto (a i)
    exact (((innerSL ℂ (u i)).continuous.tendsto _).comp (he.comp (hl i))).norm.pow 2
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun n ↦ ?_
  let m₀ := Finset.univ.sup fun i ↦ m i n
  exact sum_coeff_sq_le_of_common_stage B hB r p hp F hF x hx (normalized fun i ↦ d i n)
    (m := m₀) (fun i ↦ (B m₀).toSubalgebra.smul_mem
      (hB (Finset.le_sup (f := fun i ↦ m i n) (Finset.mem_univ i)) (hm i n)) _)
    (normalized_bound _) u v hu hv

omit [CompleteSpace H] in
private theorem centralizer_closure_eq (s : Set 𝓑) :
    Set.centralizer (closure s) = Set.centralizer s := by
  refine (Set.centralizer_subset subset_closure).antisymm fun d hd v hv ↦ ?_
  have h : IsClosed {v : 𝓑 | v * d = d * v} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact (closure_minimal (fun v hv ↦ hd v hv) h hv)

omit [CompleteSpace H] in
private theorem norm_inner_sub_le {u v w : H} (hu : ‖u‖ ≤ 1) :
    ‖⟪u, v⟫_ℂ - ⟪u, w⟫_ℂ‖ ≤ ‖v - w‖ := by
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg (v - w)))

/-- The finite-stage estimate passes to self-adjoint columns in the generated bicommutant
when the projections have a weak operator limit along a filter over the tails.
`module: bounded-rank-projections-vanish.strong` -/
theorem sum_coeff_sq_le_of_weak_limit
    (B : ℕ → StarSubalgebra ℂ 𝓑) (hB : Monotone B) (r : ℕ)
    (p : ℕ → 𝓑) (hp : ∀ n, HasRankLE (B n) r (p n))
    (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop) (x : 𝓑)
    (hx : ∀ u v, Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) F (𝓝 ⟪u, x v⟫_ℂ))
    {k : ℕ} (e : Fin k → 𝓑)
    (he : ∀ i, e i ∈ Set.centralizer (Set.centralizer (⋃ n, (B n : Set 𝓑))))
    (hsa : ∀ i, IsSelfAdjoint (e i)) (h1 : ∑ i, e i * e i ≤ 1)
    (u v : Fin k → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∑ i, ‖⟪u i, e i (x (v i))⟫_ℂ‖ ^ 2 ≤ r := by
  let A := (⨆ n, B n).topologicalClosure
  have hAc : (A : Set 𝓑) = closure (⋃ n, (B n : Set 𝓑)) := by
    change closure ((⨆ n, B n : StarSubalgebra ℂ 𝓑) : Set 𝓑) = _
    rw [_root_.StarSubalgebra.coe_iSup_of_directed hB.directed_le]
  let S : Set (Fin k → ℂ) := {w | ∑ i, ‖w i‖ ^ 2 ≤ (r : ℝ)}
  have hS : IsClosed S := isClosed_le
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm.pow 2) continuous_const
  have hmem : (fun i ↦ ⟪u i, e i (x (v i))⟫_ℂ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hb₁, hbε⟩ := CftAnyons.StarSubalgebra.exists_column_forall_norm_sub_lt A
      (_root_.StarSubalgebra.isClosed_topologicalClosure _) e
      (fun i ↦ by simpa only [hAc, centralizer_closure_eq] using he i) hsa h1 (fun i ↦ x (v i)) hε
    refine ⟨fun i ↦ ⟪u i, b i (x (v i))⟫_ℂ, ?_, ?_⟩
    · exact sum_coeff_sq_le_of_closure B hB r p hp F hF x hx b
        (fun i ↦ by rw [← hAc]; exact hb i) hb₁ u v hu hv
    · rw [dist_pi_lt_iff hε]
      intro i
      rw [dist_eq_norm]
      exact (norm_inner_sub_le (hu i)).trans_lt (hbε i i)
  exact hS.closure_subset hmem

end CftAnyons
