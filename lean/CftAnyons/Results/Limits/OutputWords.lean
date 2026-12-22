/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.ForMathlib.TotallyBoundedPointwise
public import CftAnyons.Results.Limits.HeatFunctions
public import CftAnyons.Results.Limits.StripGeneratorCalculus

/-! # Products and time translates of probes in full output

The strip unitaries of an injective positive contraction are strongly continuous in time.
Full output convergence on a heat limit is closed under adjoints, changes of the parameter,
differences, scalar multiples, products with independent parameters, and time translates with
times in a bounded interval.

The definition of full output consists of one condition on the pair `(B, b)` and the same
condition on the pair of adjoints. The private structure `HalfOutput` is that condition, and
each closure property is proved for it first.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Continuity

/-- The symbol of the strip unitaries is Lipschitz in the time, with constant one, on the
closed unit disc. -/
private theorem norm_stripUnitary_symbol_sub_le (s t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I) -
      z * Complex.exp (-(s * Real.log ‖z‖) * Complex.I)‖ ≤ |t - s| := by
  have hfactor : z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I) -
      z * Complex.exp (-(s * Real.log ‖z‖) * Complex.I) =
      z * (Complex.exp ((-(s * Real.log ‖z‖) : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * (-((t - s) * Real.log ‖z‖) : ℝ)) - 1)) := by
    rw [mul_sub (Complex.exp _), mul_one, ← Complex.exp_add, mul_sub]
    push_cast
    ring_nf
  have hlog : ‖z‖ * |Real.log ‖z‖| ≤ 1 := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · simp [← h]
    · rw [mul_comm, ← abs_of_pos h, ← abs_mul, abs_of_pos h]
      exact (Real.abs_log_mul_self_lt _ h hz).le
  rw [hfactor, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖z‖ * ‖Complex.exp (Complex.I * (-((t - s) * Real.log ‖z‖) : ℝ)) - 1‖
      ≤ ‖z‖ * (|t - s| * |Real.log ‖z‖|) := by
        refine mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_)
          (norm_nonneg z)
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
    _ = |t - s| * (‖z‖ * |Real.log ‖z‖|) := by ring
    _ ≤ |t - s| := mul_le_of_le_one_right (abs_nonneg _) hlog

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the range of `X` the strip unitaries are Lipschitz in the time. -/
private theorem norm_stripUnitary_comp_sub_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (s t : ℝ) : ‖stripUnitary X t ∘L X - stripUnitary X s ∘L X‖ ≤ |t - s| := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  rw [stripUnitary_comp X t (exists_stripUnitary X t),
    stripUnitary_comp X s (exists_stripUnitary X s),
    ← cfc_sub _ _ X (continuous_stripUnitary_symbol t).continuousOn
      (continuous_stripUnitary_symbol s).continuousOn]
  refine norm_cfc_le (abs_nonneg _) fun z hz ↦ norm_stripUnitary_symbol_sub_le s t ?_
  have hmem := spectrum_re_mem_unitInterval_of_nonneg_le_one h0 h1 hz
  rw [hsa.mem_spectrum_eq_re hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Strip unitaries of an injective positive contraction are unitary. -/
private theorem stripUnitary_mem_unitary (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) : stripUnitary X t ∈ unitary (H →L[ℂ] H) :=
  ((stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.1 t).2.2

/-- Strip unitaries of an injective positive contraction preserve the norm. `db: strip-unitary` -/
theorem norm_stripUnitary_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) (v : H) : ‖stripUnitary X t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (stripUnitary_mem_unitary X h0 h1 hinj t) v

private theorem norm_stripUnitary_le_one (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) : ‖stripUnitary X t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [norm_stripUnitary_apply X h0 h1 hinj, one_mul]

/-- The adjoint of the strip unitary at time `t` is the one at time `-t`. -/
private theorem adjoint_stripUnitary (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) :
    ContinuousLinearMap.adjoint (stripUnitary X t) = stripUnitary X (-t) := by
  have hadd := (stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.2
  have hu := stripUnitary_mem_unitary X h0 h1 hinj
  have hzero : stripUnitary X 0 = 1 := by
    have h := Unitary.star_mul_self_of_mem (hu 0)
    have h' := hadd 0 0
    rw [add_zero] at h'
    calc stripUnitary X 0 = star (stripUnitary X 0) * stripUnitary X 0 * stripUnitary X 0 := by
          rw [h, one_mul]
      _ = 1 := by rw [mul_assoc, ← h', h]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (hu t))
    (by rw [← hadd, add_neg_cancel, hzero])

/-- The strip unitaries of an injective positive contraction are strongly continuous in the
time. `module: output-words.continuity` -/
theorem continuous_stripUnitary_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (ξ : H) : Continuous fun t : ℝ ↦ stripUnitary X t ξ := by
  rw [continuous_iff_continuousAt]
  intro s
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_denseRange (C := 2)
    ((IsSelfAdjoint.of_nonneg h0).denseRange_of_injective hinj) zero_le_two
    (.of_forall fun t ↦ ?_) (fun v ↦ ?_) ξ
  · linarith [norm_sub_le (stripUnitary X t) (stripUnitary X s),
      norm_stripUnitary_le_one X h0 h1 hinj t, norm_stripUnitary_le_one X h0 h1 hinj s]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun t ↦ |t - s| * ‖v‖) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
    · exact (stripUnitary X t ∘L X - stripUnitary X s ∘L X).le_of_opNorm_le
        (norm_stripUnitary_comp_sub_le X h0 h1 s t) v
    · have : Continuous fun t : ℝ ↦ |t - s| * ‖v‖ := by fun_prop
      simpa using this.tendsto s

end Continuity

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {P : HeatLimit l K G 𝓗} {Θ Θ' : Type*}
  {B C : Θ → ∀ i, K i →L[ℂ] K i} {b c : Θ → 𝓗 →L[ℂ] 𝓗}

/-- The conditions of full output convergence that concern the operators and not their
adjoints, with a nonnegative bound. -/
private structure HalfOutput (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) : Prop where
  bound : ∃ M : ℝ, 0 ≤ M ∧ (∀ θ i, ‖B θ i‖ ≤ M) ∧ ∀ θ, ‖b θ‖ ≤ M
  totallyBounded : ∀ ξ : 𝓗, TotallyBounded (Set.range fun θ ↦ b θ ξ)
  tendsto : ∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
    ‖(P.emb i).toContinuousLinearMap (B θ i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ))) -
      P.limitEmb.toContinuousLinearMap (b θ ξ)‖ < ε

private theorem fullOutput_iff : P.FullOutput B b ↔ HalfOutput P B b ∧
    HalfOutput P (fun θ i ↦ ContinuousLinearMap.adjoint (B θ i))
      (fun θ ↦ ContinuousLinearMap.adjoint (b θ)) := by
  constructor
  · intro h
    obtain ⟨M, hB, hb⟩ := h.bound
    have hB' θ i : ‖B θ i‖ ≤ max M 0 := (hB θ i).trans (le_max_left _ _)
    have hb' θ : ‖b θ‖ ≤ max M 0 := (hb θ).trans (le_max_left _ _)
    exact ⟨⟨⟨_, le_max_right _ _, hB', hb'⟩, h.totallyBounded, h.tendsto⟩,
      ⟨⟨_, le_max_right _ _, fun θ i ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hB' θ i),
        fun θ ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hb' θ)⟩,
        h.totallyBounded_adjoint, h.tendsto_adjoint⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨M, -, hM⟩ := h.bound
    exact ⟨⟨M, hM⟩, h.totallyBounded, h'.totallyBounded, h.tendsto, h'.tendsto⟩

private theorem HalfOutput.reindex (h : HalfOutput P B b) (f : Θ' → Θ) :
    HalfOutput P (fun μ ↦ B (f μ)) (fun μ ↦ b (f μ)) where
  bound := by
    obtain ⟨M, h0, hB, hb⟩ := h.bound
    exact ⟨M, h0, fun μ ↦ hB (f μ), fun μ ↦ hb (f μ)⟩
  totallyBounded ξ := (h.totallyBounded ξ).subset (Set.range_comp_subset_range f fun θ ↦ b θ ξ)
  tendsto ξ ε hε := (h.tendsto ξ ε hε).mono fun _ hi μ ↦ hi (f μ)

private theorem HalfOutput.sub (hB : HalfOutput P B b) (hC : HalfOutput P C c) :
    HalfOutput P (fun θ i ↦ B θ i - C θ i) (fun θ ↦ b θ - c θ) where
  bound := by
    obtain ⟨M, hM, hB, hb⟩ := hB.bound
    obtain ⟨N, hN, hC, hc⟩ := hC.bound
    exact ⟨M + N, add_nonneg hM hN,
      fun θ i ↦ (norm_sub_le _ _).trans (add_le_add (hB θ i) (hC θ i)),
      fun θ ↦ (norm_sub_le _ _).trans (add_le_add (hb θ) (hc θ))⟩
  totallyBounded ξ := (hB.totallyBounded ξ).range_sub (hC.totallyBounded ξ)
  tendsto ξ ε hε := by
    filter_upwards [hB.tendsto ξ _ (half_pos hε), hC.tendsto ξ _ (half_pos hε)] with i h1 h2 θ
    simp only [sub_apply, map_sub]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith [h1 θ, h2 θ])

private theorem HalfOutput.smul (α : ℂ) (h : HalfOutput P B b) :
    HalfOutput P (fun θ i ↦ α • B θ i) (fun θ ↦ α • b θ) where
  bound := by
    obtain ⟨M, hM, hB, hb⟩ := h.bound
    exact ⟨‖α‖ * M, by positivity,
      fun θ i ↦ (norm_smul_le _ _).trans (by gcongr; exact hB θ i),
      fun θ ↦ (norm_smul_le _ _).trans (by gcongr; exact hb θ)⟩
  totallyBounded ξ := by
    refine ((h.totallyBounded ξ).image (uniformContinuous_const_smul α)).subset ?_
    rintro _ ⟨θ, rfl⟩
    exact ⟨_, ⟨θ, rfl⟩, rfl⟩
  tendsto ξ ε hε := by
    filter_upwards [h.tendsto ξ (ε / (‖α‖ + 1)) (by positivity)] with i hi θ
    simp only [smul_apply, map_smul]
    rw [← smul_sub, norm_smul]
    have h1 := (lt_div_iff₀ (by positivity)).mp (hi θ)
    refine lt_of_le_of_lt ?_ h1
    rw [mul_comm]
    gcongr
    linarith

private theorem HalfOutput.comp {C' : Θ' → ∀ i, K i →L[ℂ] K i} {c' : Θ' → 𝓗 →L[ℂ] 𝓗}
    (hB : HalfOutput P B b) (hC : HalfOutput P C' c') :
    HalfOutput P (fun (p : Θ × Θ') i ↦ B p.1 i ∘L C' p.2 i) (fun p ↦ b p.1 ∘L c' p.2) := by
  obtain ⟨M, hM, hBM, hbM⟩ := hB.bound
  obtain ⟨N, hN, hCN, hcN⟩ := hC.bound
  refine ⟨⟨M * N, mul_nonneg hM hN,
    fun p i ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exacts [hBM _ _, hCN _ _]),
    fun p ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exacts [hbM _, hcN _])⟩,
    fun ξ ↦ ContinuousLinearMap.totallyBounded_range_apply hbM hB.totallyBounded
      (hC.totallyBounded ξ), fun ξ ε hε ↦ ?_⟩
  let E : ι → Θ → 𝓗 →L[ℂ] G := fun i θ ↦
    (P.emb i).toContinuousLinearMap ∘L B θ i ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ∘L
        P.limitEmb.toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L b θ
  have hE i θ : ‖E i θ‖ ≤ M + M := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
      calc _ = ‖B θ i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap v))‖ := (P.emb i).norm_map _
        _ ≤ M * ‖v‖ := (B θ i).le_of_opNorm_le_of_le (hBM θ i)
            (((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans_eq
              (P.limitEmb.norm_map v))
    · refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
      exact (P.limitEmb.norm_map _).trans_le ((b θ).le_of_opNorm_le (hbM θ) v)
  filter_upwards [hC.tendsto ξ (ε / (2 * (M + 1))) (by positivity),
    ContinuousLinearMap.eventually_forall_norm_apply_lt hE hB.tendsto (hC.totallyBounded ξ)
      (half_pos hε)] with i h1 h2 p
  have hpt (z : K i) : ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      ((P.emb i).toContinuousLinearMap z) = z :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (P.emb i)) z
  set j := (P.emb i).toContinuousLinearMap with hj
  set J := P.limitEmb.toContinuousLinearMap
  set w := j (C' p.2 i (ContinuousLinearMap.adjoint j (J ξ))) - J (c' p.2 ξ) with hw
  have hsplit : j ((B p.1 i ∘L C' p.2 i) (ContinuousLinearMap.adjoint j (J ξ))) -
      J ((b p.1 ∘L c' p.2) ξ) =
      j (B p.1 i (ContinuousLinearMap.adjoint j w)) + E i p.1 (c' p.2 ξ) := by
    change _ = _ + (j (B p.1 i (ContinuousLinearMap.adjoint j (J (c' p.2 ξ)))) -
      J (b p.1 (c' p.2 ξ)))
    rw [hw, map_sub, hpt, map_sub, map_sub]
    simp only [ContinuousLinearMap.comp_apply]
    abel
  have hfirst : ‖j (B p.1 i (ContinuousLinearMap.adjoint j w))‖ ≤ ε / 2 := by
    calc _ = ‖B p.1 i (ContinuousLinearMap.adjoint j w)‖ := (P.emb i).norm_map _
      _ ≤ (M + 1) * (ε / (2 * (M + 1))) := (B p.1 i).le_of_opNorm_le_of_le
          ((hBM _ _).trans (by linarith))
          (((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans (h1 p.2).le)
      _ = ε / 2 := by field_simp
  rw [hsplit]
  linarith [norm_add_le (j (B p.1 i (ContinuousLinearMap.adjoint j w))) (E i p.1 (c' p.2 ξ)),
    h2 p.1 p.2]

/-- Full output convergence passes to the adjoints. `module: output-words.adjoint` -/
theorem HeatLimit.FullOutput.adjoint (hB : P.FullOutput B b) :
    P.FullOutput (fun θ i ↦ ContinuousLinearMap.adjoint (B θ i))
      (fun θ ↦ ContinuousLinearMap.adjoint (b θ)) := by
  obtain ⟨h, h'⟩ := fullOutput_iff.mp hB
  exact fullOutput_iff.mpr ⟨h', by simpa only [ContinuousLinearMap.adjoint_adjoint] using h⟩

/-- Full output convergence is kept by any change of the parameter.
`module: output-words.reindex` -/
theorem HeatLimit.FullOutput.reindex (hB : P.FullOutput B b) (f : Θ' → Θ) :
    P.FullOutput (fun μ ↦ B (f μ)) (fun μ ↦ b (f μ)) := by
  obtain ⟨h, h'⟩ := fullOutput_iff.mp hB
  exact fullOutput_iff.mpr ⟨h.reindex f, h'.reindex f⟩

/-- Full output convergence passes to differences over the same parameter type.
`module: output-words.sub` -/
theorem HeatLimit.FullOutput.sub (hB : P.FullOutput B b) (hC : P.FullOutput C c) :
    P.FullOutput (fun θ i ↦ B θ i - C θ i) (fun θ ↦ b θ - c θ) := by
  obtain ⟨h, h'⟩ := fullOutput_iff.mp hB
  obtain ⟨k, k'⟩ := fullOutput_iff.mp hC
  exact fullOutput_iff.mpr ⟨h.sub k, by simpa only [map_sub] using h'.sub k'⟩

/-- Full output convergence passes to scalar multiples. `module: output-words.smul` -/
theorem HeatLimit.FullOutput.smul (α : ℂ) (hB : P.FullOutput B b) :
    P.FullOutput (fun θ i ↦ α • B θ i) (fun θ ↦ α • b θ) := by
  obtain ⟨h, h'⟩ := fullOutput_iff.mp hB
  exact fullOutput_iff.mpr ⟨h.smul α, by simpa only [map_smulₛₗ] using h'.smul (starRingEnd ℂ α)⟩

/-- Products of two families in full output convergence converge in full output, uniformly in
the pair of parameters. `module: output-words.product` -/
theorem HeatLimit.FullOutput.comp {C' : Θ' → ∀ i, K i →L[ℂ] K i} {c' : Θ' → 𝓗 →L[ℂ] 𝓗}
    (hB : P.FullOutput B b) (hC : P.FullOutput C' c') :
    P.FullOutput (fun (p : Θ × Θ') i ↦ B p.1 i ∘L C' p.2 i) (fun p ↦ b p.1 ∘L c' p.2) := by
  obtain ⟨h, h'⟩ := fullOutput_iff.mp hB
  obtain ⟨k, k'⟩ := fullOutput_iff.mp hC
  exact fullOutput_iff.mpr ⟨h.comp k, by
    simpa only [ContinuousLinearMap.adjoint_comp] using (k'.comp h').reindex
      fun p : Θ × Θ' ↦ (p.2, p.1)⟩

/-- The times of a bounded interval, negated. -/
private def negTime {T : ℝ} (t : Set.Icc (-T) T) : Set.Icc (-T) T :=
  ⟨-t, neg_le_neg t.2.2, neg_le.mp t.2.1⟩

/-- The strip unitaries converge in full output, uniformly for times in a bounded interval. -/
private theorem fullOutput_stripUnitary (P : HeatLimit l K G 𝓗) (T : ℝ) :
    P.FullOutput (fun (t : Set.Icc (-T) T) i ↦ stripUnitary (P.heat i) (t : ℝ))
      (fun t ↦ stripUnitary P.limitHeat (t : ℝ)) := by
  have h : HalfOutput P (fun (t : Set.Icc (-T) T) i ↦ stripUnitary (P.heat i) (t : ℝ))
      (fun t ↦ stripUnitary P.limitHeat (t : ℝ)) := by
    refine ⟨⟨1, zero_le_one, fun t i ↦ norm_stripUnitary_le_one _ (P.heat_nonneg i)
      (P.heat_le_one i) (P.heat_injective i) t, fun t ↦ norm_stripUnitary_le_one _
      P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective t⟩, fun ξ ↦ ?_, fun ξ ε hε ↦ ?_⟩
    · exact (isCompact_range ((continuous_stripUnitary_apply P.limitHeat P.limitHeat_nonneg
        P.limitHeat_le_one P.limitHeat_injective ξ).comp continuous_subtype_val)).totallyBounded
    · exact (P.tendsto_stripUnitary T ξ ε hε).mono fun i hi t ↦ hi t t.2
  refine fullOutput_iff.mpr ⟨h, ?_⟩
  have hi (t : ℝ) i := adjoint_stripUnitary _ (P.heat_nonneg i) (P.heat_le_one i)
    (P.heat_injective i) t
  have hl := adjoint_stripUnitary _ P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective
  simp only [hi, hl]
  exact h.reindex negTime

/-- Time translates of a family in full output convergence converge in full output, uniformly
for times in a bounded interval. `module: output-words.translate` -/
theorem HeatLimit.FullOutput.timeTranslate (hB : P.FullOutput B b) (T : ℝ) :
    P.FullOutput
      (fun (p : Θ × Set.Icc (-T) T) i ↦ CftAnyons.timeTranslate (P.heat i) (p.2 : ℝ) (B p.1 i))
      (fun p ↦ CftAnyons.timeTranslate P.limitHeat (p.2 : ℝ) (b p.1)) :=
  ((fullOutput_stripUnitary P T).comp (hB.comp (fullOutput_stripUnitary P T))).reindex
    fun p : Θ × Set.Icc (-T) T ↦ (p.2, (p.1, negTime p.2))

end CftAnyons
