/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.ThermalDefect
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.ForMathlib.CfcIntertwining
public import CftAnyons.ForMathlib.ProdL2Operators
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.StripGeneratorCalculus

/-! # Probes between two labels are probes on the direct sum

Two heat limits along the same filter have a direct sum, which is again a heat limit. A probe `B`
from the first label to the second becomes the block operator `(x, y) ↦ (0, B x)` on the sum. Its
thermal defect is the defect of `B` weighted with the heat of the input label, and the defect of its
adjoint is weighted with the heat of the output label. Norms between energy bands, weak limits and
full output convergence on the sum are the corresponding statements between the two labels.

Operators on a direct sum are named by their values on pairs. The spectral facts rest on one
remark: in finite dimension an intertwining relation `D ∘L V = V ∘L S` passes to all functions of
`D` and `S`, and it is applied to the two inclusions into the sum.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Inclusions

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The inclusion of the first summand. -/
private noncomputable def inlL : E →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L .inl ℂ E F

/-- The inclusion of the second summand. -/
private noncomputable def inrL : F →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L .inr ℂ E F

variable {E F}

private theorem inlL_apply (x : E) : inlL E F x = WithLp.toLp 2 (x, 0) := rfl

private theorem inrL_apply (y : F) : inrL E F y = WithLp.toLp 2 (0, y) := rfl

private theorem toLp_eq_add (x : E) (y : F) :
    WithLp.toLp 2 (x, y) = inlL E F x + inrL E F y := by
  rw [inlL_apply, inrL_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

/-- A block diagonal operator intertwines the first inclusion with its first block. -/
private theorem comp_inlL {S : E →L[ℂ] E} {R : F →L[ℂ] F}
    {D : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
    (hD : ∀ x y, D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (S x, R y)) :
    D ∘L inlL E F = inlL E F ∘L S := by
  ext1 x
  exact (hD x 0).trans (by rw [map_zero]; rfl)

/-- A block diagonal operator intertwines the second inclusion with its second block. -/
private theorem comp_inrL {S : E →L[ℂ] E} {R : F →L[ℂ] F}
    {D : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
    (hD : ∀ x y, D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (S x, R y)) :
    D ∘L inrL E F = inrL E F ∘L R := by
  ext1 y
  exact (hD 0 y).trans (by rw [map_zero]; rfl)

/-- An operator that intertwines both inclusions is block diagonal. -/
private theorem apply_toLp_of_comp {S : E →L[ℂ] E} {R : F →L[ℂ] F}
    {D : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
    (h₁ : D ∘L inlL E F = inlL E F ∘L S) (h₂ : D ∘L inrL E F = inrL E F ∘L R) (x : E) (y : F) :
    D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (S x, R y) := by
  rw [toLp_eq_add, toLp_eq_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)

end Inclusions

section TraceNorm

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- Composition with contractions does not increase the extended trace norm. -/
private theorem extendedTraceNorm_comp_comp_le_self {T : E →L[ℂ] F} {A : F →L[ℂ] F'}
    {B : E' →L[ℂ] E} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ x, ‖B x‖ ≤ ‖x‖) :
    extendedTraceNorm (A ∘L T ∘L B) ≤ extendedTraceNorm T := by
  have hA' : ‖A‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (A.opNorm_le_bound zero_le_one (by simpa using hA))
  have hB' : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (B.opNorm_le_bound zero_le_one (by simpa using hB))
  calc extendedTraceNorm (A ∘L T ∘L B) ≤ ‖A‖ₑ * extendedTraceNorm T * ‖B‖ₑ :=
        extendedTraceNorm_comp_comp_le A T B
    _ ≤ 1 * extendedTraceNorm T * 1 := by gcongr
    _ = extendedTraceNorm T := by rw [one_mul, mul_one]

/-- Step <1>8: the extended trace norm of a block diagonal operator is at most the sum of those of
the blocks. -/
private theorem extendedTraceNorm_le_add_of_diag {S : E →L[ℂ] E'} {R : F →L[ℂ] F'}
    {T : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E' × F')}
    (hT : ∀ x y, T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (S x, R y)) :
    extendedTraceNorm T ≤ extendedTraceNorm S + extendedTraceNorm R := by
  have hsum : T = inlL E' F' ∘L S ∘L WithLp.fstL 2 ℂ E F +
      inrL E' F' ∘L R ∘L WithLp.sndL 2 ℂ E F :=
    ContinuousLinearMap.ext_toLp fun x y ↦ (hT x y).trans (toLp_eq_add _ _)
  rw [hsum]
  refine (extendedTraceNorm_isNorm _ _ 1).2.1.trans (add_le_add ?_ ?_)
  · exact extendedTraceNorm_comp_comp_le_self (fun x ↦ (WithLp.norm_toLp_fst 2 E' F' x).le)
      fun z ↦ WithLp.norm_fst_le _ z
  · exact extendedTraceNorm_comp_comp_le_self (fun y ↦ (WithLp.norm_toLp_snd 2 E' F' y).le)
      fun z ↦ WithLp.norm_snd_le _ z

end TraceNorm

section HeatLimits

variable {ι : Type*} {l : Filter ι}
  {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {K' : ι → Type*} [∀ i, NormedAddCommGroup (K' i)] [∀ i, InnerProductSpace ℂ (K' i)]
  [∀ i, FiniteDimensional ℂ (K' i)]
  {G 𝓗 G' 𝓗' : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗'] [CompleteSpace 𝓗']

/-- Step <1>6: the block diagonal operator of two heats is a heat. -/
private theorem heat_of_diag {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : E →L[ℂ] E} {R : F →L[ℂ] F} {D : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
    (hD : ∀ x y, D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (S x, R y))
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hS : Function.Injective S)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hR : Function.Injective R) :
    0 ≤ D ∧ D ≤ 1 ∧ Function.Injective D := by
  refine ⟨ContinuousLinearMap.nonneg_of_diag hD hS0 hR0, ?_, fun z w hzw ↦ ?_⟩
  · refine sub_nonneg.mp (ContinuousLinearMap.nonneg_of_diag (S := 1 - S) (R := 1 - R)
      (fun x y ↦ ?_) (sub_nonneg.mpr hS1) (sub_nonneg.mpr hR1))
    rw [sub_apply, hD]
    rfl
  · have h : WithLp.toLp 2 (S z.fst, R z.snd) = WithLp.toLp 2 (S w.fst, R w.snd) :=
      (hD z.fst z.snd).symm.trans (hzw.trans (hD w.fst w.snd))
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg WithLp.ofLp h)
    exact congrArg (WithLp.toLp 2) (Prod.ext (hS h₁) (hR h₂))

/-- Two heat limits along the same filter have a direct sum: the heats, the limit heat and the
comparison isometries are block diagonal. `module: thermal-sectors.sum` -/
theorem HeatLimit.exists_prod (P : HeatLimit l K G 𝓗) (P' : HeatLimit l K' G' 𝓗') :
    ∃ Q : HeatLimit l (fun i ↦ WithLp 2 (K i × K' i)) (WithLp 2 (G × G')) (WithLp 2 (𝓗 × 𝓗')),
      (∀ i (x : K i) (y : K' i),
        Q.heat i (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.heat i x, P'.heat i y)) ∧
      (∀ (x : 𝓗) (y : 𝓗'),
        Q.limitHeat (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.limitHeat x, P'.limitHeat y)) ∧
      (∀ i (x : K i) (y : K' i),
        Q.emb i (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.emb i x, P'.emb i y)) ∧
      ∀ (x : 𝓗) (y : 𝓗'),
        Q.limitEmb (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.limitEmb x, P'.limitEmb y) := by
  choose D hD using fun i ↦ ContinuousLinearMap.exists_diag (P.heat i) (P'.heat i)
  obtain ⟨D₀, hD₀⟩ := ContinuousLinearMap.exists_diag P.limitHeat P'.limitHeat
  choose j hj using fun i ↦ LinearIsometry.exists_diag (P.emb i) (P'.emb i)
  obtain ⟨J, hJ⟩ := LinearIsometry.exists_diag P.limitEmb P'.limitEmb
  have hheat i := heat_of_diag (hD i) (P.heat_nonneg i) (P.heat_le_one i) (P.heat_injective i)
    (P'.heat_nonneg i) (P'.heat_le_one i) (P'.heat_injective i)
  have hlimit := heat_of_diag hD₀ P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective
    P'.limitHeat_nonneg P'.limitHeat_le_one P'.limitHeat_injective
  have hjadj i := ContinuousLinearMap.adjoint_toLp_of_diag (S := (P.emb i).toContinuousLinearMap)
    (R := (P'.emb i).toContinuousLinearMap) (T := (j i).toContinuousLinearMap) (hj i)
  have hJadj := ContinuousLinearMap.adjoint_toLp_of_diag (S := P.limitEmb.toContinuousLinearMap)
    (R := P'.limitEmb.toContinuousLinearMap) (T := J.toContinuousLinearMap) hJ
  refine ⟨⟨D, fun i ↦ (hheat i).1, fun i ↦ (hheat i).2.1, fun i ↦ (hheat i).2.2, D₀, hlimit.1,
    hlimit.2.1, hlimit.2.2, j, J, ?_, ?_⟩, hD, hD₀, hj, hJ⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨P.extendedTraceNorm_limitHeat_ne_top,
      P'.extendedTraceNorm_limitHeat_ne_top⟩) (extendedTraceNorm_le_add_of_diag hD₀)
  · have hsum := P.tendsto_extendedTraceNorm.add P'.tendsto_extendedTraceNorm
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ extendedTraceNorm_le_add_of_diag fun x y ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hjadj, hJadj, hD, hD₀,
      LinearIsometry.coe_toContinuousLinearMap, hj, hJ, ← WithLp.toLp_sub, Prod.mk_sub_mk]

/-- Step <1>19 (iii): the form in which `HeatLimit.FullOutput` states convergence. -/
private theorem tendsto_norm_zero_iff_forall_lt {V : Type*} [NormedAddCommGroup V] {f : ι → V} :
    Tendsto (fun i ↦ ‖f i‖) l (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ‖f i‖ < ε := by
  simp [Metric.tendsto_nhds]

/-- A probe between two labels and its block operator on the direct sum have the same norm, the same
weak limits, the same full output convergence and the same weak limits of the two squares.
`module: thermal-sectors.transfer` -/
theorem HeatLimit.transfer_block (P : HeatLimit l K G 𝓗) (P' : HeatLimit l K' G' 𝓗')
    (Q : HeatLimit l (fun i ↦ WithLp 2 (K i × K' i)) (WithLp 2 (G × G')) (WithLp 2 (𝓗 × 𝓗')))
    (hemb : ∀ i (x : K i) (y : K' i),
      Q.emb i (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.emb i x, P'.emb i y))
    (hlimitEmb : ∀ (x : 𝓗) (y : 𝓗'),
      Q.limitEmb (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (P.limitEmb x, P'.limitEmb y))
    (B : ∀ i, K i →L[ℂ] K' i) (b : 𝓗 →L[ℂ] 𝓗')
    (Bt : ∀ i, WithLp 2 (K i × K' i) →L[ℂ] WithLp 2 (K i × K' i))
    (hBt : ∀ i x y, Bt i (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, B i x))
    (bt : WithLp 2 (𝓗 × 𝓗') →L[ℂ] WithLp 2 (𝓗 × 𝓗'))
    (hbt : ∀ x y, bt (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, b x)) :
    (∀ i, ‖Bt i‖ = ‖B i‖) ∧
    (Q.HasWeakLimit Bt bt ↔ ∀ (ξ : 𝓗) (η : 𝓗'), Tendsto (fun i ↦
        ⟪P'.limitEmb η, P'.emb i (B i (ContinuousLinearMap.adjoint
          (P.emb i).toContinuousLinearMap (P.limitEmb ξ)))⟫_ℂ) l (𝓝 ⟪η, b ξ⟫_ℂ)) ∧
    (Q.FullOutput (Θ := Unit) (fun _ ↦ Bt) (fun _ ↦ bt) ↔
      (∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) ∧
      (∀ ξ : 𝓗, Tendsto (fun i ↦ ‖P'.emb i (B i (ContinuousLinearMap.adjoint
          (P.emb i).toContinuousLinearMap (P.limitEmb ξ))) - P'.limitEmb (b ξ)‖) l (𝓝 0)) ∧
      ∀ η : 𝓗', Tendsto (fun i ↦ ‖P.emb i (ContinuousLinearMap.adjoint (B i)
          (ContinuousLinearMap.adjoint (P'.emb i).toContinuousLinearMap (P'.limitEmb η))) -
          P.limitEmb (ContinuousLinearMap.adjoint b η)‖) l (𝓝 0)) ∧
    (Q.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (Bt i) ∘L Bt i)
        (ContinuousLinearMap.adjoint bt ∘L bt) ↔
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (B i) ∘L B i)
        (ContinuousLinearMap.adjoint b ∘L b)) ∧
    (Q.HasWeakLimit (fun i ↦ Bt i ∘L ContinuousLinearMap.adjoint (Bt i))
        (bt ∘L ContinuousLinearMap.adjoint bt) ↔
      P'.HasWeakLimit (fun i ↦ B i ∘L ContinuousLinearMap.adjoint (B i))
        (b ∘L ContinuousLinearMap.adjoint b)) := by
  have hadj i := ContinuousLinearMap.adjoint_toLp_of_diag (S := (P.emb i).toContinuousLinearMap)
    (R := (P'.emb i).toContinuousLinearMap) (T := (Q.emb i).toContinuousLinearMap) (hemb i)
  have hBt' i := ContinuousLinearMap.adjoint_toLp_of_lower (hBt i)
  have hbt' := ContinuousLinearMap.adjoint_toLp_of_lower hbt
  have hnorm i : ‖Bt i‖ = ‖B i‖ := ContinuousLinearMap.norm_eq_of_lower (hBt i)
  refine ⟨hnorm, ⟨fun h ξ η ↦ ?_, fun h ξ η ↦ ?_⟩, ⟨fun h ↦ ⟨?_, fun ξ ↦ ?_, fun η ↦ ?_⟩,
    fun ⟨⟨M, hM⟩, h₁, h₂⟩ ↦ ⟨⟨max M ‖bt‖, fun _ i ↦ ?_, fun _ ↦ le_max_right _ _⟩, fun ξ ↦ ?_,
      fun ξ ↦ ?_, fun ξ ε hε ↦ ?_, fun ξ ε hε ↦ ?_⟩⟩,
    ⟨fun h ξ η ↦ ?_, fun h ξ η ↦ ?_⟩, ⟨fun h ξ η ↦ ?_, fun h ξ η ↦ ?_⟩⟩
  · simpa [hadj, hBt, hbt, hemb, hlimitEmb] using h (WithLp.toLp 2 (ξ, 0)) (WithLp.toLp 2 (0, η))
  · obtain ⟨ξ₁, ξ₂⟩ := ξ
    obtain ⟨η₁, η₂⟩ := η
    simpa [hadj, hBt, hbt, hemb, hlimitEmb] using h ξ₁ η₂
  · obtain ⟨M, hM, -⟩ := h.bound
    exact ⟨M, fun i ↦ (hnorm i).symm.trans_le (hM () i)⟩
  · refine tendsto_norm_zero_iff_forall_lt.2 fun ε hε ↦ ?_
    filter_upwards [h.tendsto (WithLp.toLp 2 (ξ, 0)) ε hε] with i hi
    simpa [hadj, hBt, hbt, hemb, hlimitEmb, ← WithLp.toLp_sub] using hi ()
  · refine tendsto_norm_zero_iff_forall_lt.2 fun ε hε ↦ ?_
    filter_upwards [h.tendsto_adjoint (WithLp.toLp 2 (0, η)) ε hε] with i hi
    simpa [hadj, hBt', hbt', hemb, hlimitEmb, ← WithLp.toLp_sub] using hi ()
  · exact (hnorm i).trans_le ((hM i).trans (le_max_left _ _))
  · rw [Set.range_const]
    exact totallyBounded_singleton _
  · rw [Set.range_const]
    exact totallyBounded_singleton _
  · obtain ⟨ξ₁, ξ₂⟩ := ξ
    filter_upwards [tendsto_norm_zero_iff_forall_lt.1 (h₁ ξ₁) ε hε] with i hi _
    simpa [hadj, hBt, hbt, hemb, hlimitEmb, ← WithLp.toLp_sub] using hi
  · obtain ⟨ξ₁, ξ₂⟩ := ξ
    filter_upwards [tendsto_norm_zero_iff_forall_lt.1 (h₂ ξ₂) ε hε] with i hi _
    simpa [hadj, hBt', hbt', hemb, hlimitEmb, ← WithLp.toLp_sub] using hi
  · simpa [hadj, hBt, hbt, hBt', hbt', hemb, hlimitEmb] using
      h (WithLp.toLp 2 (ξ, 0)) (WithLp.toLp 2 (η, 0))
  · obtain ⟨ξ₁, ξ₂⟩ := ξ
    obtain ⟨η₁, η₂⟩ := η
    simpa [hadj, hBt, hbt, hBt', hbt', hemb, hlimitEmb] using h ξ₁ η₁
  · simpa [hadj, hBt, hbt, hBt', hbt', hemb, hlimitEmb] using
      h (WithLp.toLp 2 (0, ξ)) (WithLp.toLp 2 (0, η))
  · obtain ⟨ξ₁, ξ₂⟩ := ξ
    obtain ⟨η₁, η₂⟩ := η
    simpa [hadj, hBt, hbt, hBt', hbt', hemb, hlimitEmb] using h ξ₂ η₂

end HeatLimits

section Finite

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- The strip unitaries of intertwined heats on finite-dimensional spaces are intertwined. -/
private theorem stripUnitary_comp_of_comp_eq {D : E' →L[ℂ] E'} {S : E →L[ℂ] E} {V : E →L[ℂ] E'}
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hinj : Function.Injective S) (h : D ∘L V = V ∘L S) (t : ℝ) :
    stripUnitary D t ∘L V = V ∘L stripUnitary S t := by
  ext1 x
  obtain ⟨y, rfl⟩ : ∃ y, S y = x :=
    (LinearMap.injective_iff_surjective (f := S.toLinearMap)).1 hinj x
  have hUD := DFunLike.congr_fun (stripUnitary_comp D t (exists_stripUnitary D t)) (V y)
  have hUS := DFunLike.congr_fun (stripUnitary_comp S t (exists_stripUnitary S t)) y
  have hf := DFunLike.congr_fun (ContinuousLinearMap.cfc_comp_of_comp_eq
    (IsSelfAdjoint.of_nonneg hD).isStarNormal (IsSelfAdjoint.of_nonneg hS).isStarNormal h
    (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I))) y
  calc stripUnitary D t (V (S y)) = stripUnitary D t (D (V y)) :=
        congrArg _ (DFunLike.congr_fun h y).symm
    _ = V (stripUnitary S t (S y)) := hUD.trans (hf.trans (congrArg V hUS.symm))

/-- Step <1>12: the adjoint of the strip unitary at time `t` is the one at time `-t`. -/
private theorem adjoint_stripUnitary {X : E →L[ℂ] E} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) :
    ContinuousLinearMap.adjoint (stripUnitary X t) = stripUnitary X (-t) := by
  obtain ⟨-, -, -, -, -, -, -, hU, hadd⟩ := stripGenerator_isSelfAdjoint X h0 h1 hinj
  have hzero : stripUnitary X 0 = 1 := by
    have h := Unitary.star_mul_self_of_mem (hU 0).2.2
    have h' := hadd 0 0
    rw [add_zero] at h'
    calc stripUnitary X 0 = star (stripUnitary X 0) * stripUnitary X 0 * stripUnitary X 0 := by
          rw [h, one_mul]
      _ = 1 := by rw [mul_assoc, ← h', h]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (hU t).2.2)
    (by rw [← hadd, add_neg_cancel, hzero])

/-- The thermal defects of a block operator on a direct sum: that of `B` carries the heat of the
input label, and that of its adjoint carries the heat of the output label.
`module: thermal-sectors.defect` -/
theorem thermalDefect_block (X : E →L[ℂ] E) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X)
    (X' : E' →L[ℂ] E') (h0' : 0 ≤ X') (h1' : X' ≤ 1) (hinj' : Function.Injective X')
    (B : E →L[ℂ] E') (D Bt : WithLp 2 (E × E') →L[ℂ] WithLp 2 (E × E'))
    (hD : ∀ x y, D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (X x, X' y))
    (hBt : ∀ x y, Bt (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, B x)) (δ : ℝ) :
    thermalDefect D δ Bt = (2 * δ)⁻¹ * ∫ t in (-δ)..δ,
        (LinearMap.trace ℂ E ((X ∘L ContinuousLinearMap.adjoint
            (stripUnitary X' t ∘L B ∘L stripUnitary X (-t) - B) ∘L
          (stripUnitary X' t ∘L B ∘L stripUnitary X (-t) - B) : E →L[ℂ] E) : E →ₗ[ℂ] E)).re ∧
    thermalDefect D δ (ContinuousLinearMap.adjoint Bt) = (2 * δ)⁻¹ * ∫ t in (-δ)..δ,
        (LinearMap.trace ℂ E' ((X' ∘L (stripUnitary X' t ∘L B ∘L stripUnitary X (-t) - B) ∘L
          ContinuousLinearMap.adjoint (stripUnitary X' t ∘L B ∘L stripUnitary X (-t) - B) :
            E' →L[ℂ] E') : E' →ₗ[ℂ] E')).re := by
  obtain ⟨hD0, hD1, hDinj⟩ := heat_of_diag hD h0 h1 hinj h0' h1' hinj'
  have hU t := apply_toLp_of_comp (stripUnitary_comp_of_comp_eq hD0 h0 hinj (comp_inlL hD) t)
    (stripUnitary_comp_of_comp_eq hD0 h0' hinj' (comp_inrL hD) t)
  let C t := stripUnitary X' t ∘L B ∘L stripUnitary X (-t) - B
  have hY t x y : (timeTranslate D t Bt - Bt) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (0, C t x) := by
    simp only [C, timeTranslate, sub_apply, ContinuousLinearMap.comp_apply, hU, hBt, map_zero,
      ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  have hY' t := ContinuousLinearMap.adjoint_toLp_of_lower (hY t)
  have hZ t : timeTranslate D t (ContinuousLinearMap.adjoint Bt) - ContinuousLinearMap.adjoint Bt =
      ContinuousLinearMap.adjoint (timeTranslate D t Bt - Bt) := by
    simp only [timeTranslate, map_sub, ContinuousLinearMap.adjoint_comp,
      adjoint_stripUnitary hD0 hD1 hDinj, neg_neg, ContinuousLinearMap.comp_assoc]
  constructor
  · rw [thermalDefect]
    congr 2
    funext t
    rw [LinearMap.trace_eq_add_of_diag (R := 0)
      (S := (X ∘L ContinuousLinearMap.adjoint (C t) ∘L C t).toLinearMap)
      (fun x y ↦ ?_), map_zero, add_zero]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hY, hY', hD, map_zero,
      LinearMap.zero_apply]
  · rw [thermalDefect]
    congr 2
    funext t
    rw [hZ, ContinuousLinearMap.adjoint_adjoint,
      LinearMap.trace_eq_add_of_diag (S := 0)
      (R := (X' ∘L C t ∘L ContinuousLinearMap.adjoint (C t)).toLinearMap)
      (fun x y ↦ ?_), map_zero, zero_add]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hY, hY', hD, map_zero,
      LinearMap.zero_apply]

/-- The part of a block operator on a direct sum between two energy bands has the norm of the
corresponding part of the probe between the two labels. `module: thermal-sectors.bands` -/
theorem norm_energyBand_block (X : E →L[ℂ] E) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X)
    (X' : E' →L[ℂ] E') (h0' : 0 ≤ X') (h1' : X' ≤ 1) (hinj' : Function.Injective X')
    (B : E →L[ℂ] E') (D Bt : WithLp 2 (E × E') →L[ℂ] WithLp 2 (E × E'))
    (hD : ∀ x y, D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (X x, X' y))
    (hBt : ∀ x y, Bt (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, B x)) (q r : ℝ) :
    ‖(1 - energyBand D q) ∘L Bt ∘L energyBand D r‖ =
      ‖(1 - energyBand X' q) ∘L B ∘L energyBand X r‖ ∧
    ‖(1 - energyBand D q) ∘L ContinuousLinearMap.adjoint Bt ∘L energyBand D r‖ =
      ‖(1 - energyBand X q) ∘L ContinuousLinearMap.adjoint B ∘L energyBand X' r‖ := by
  have hsa := IsSelfAdjoint.of_nonneg (heat_of_diag hD h0 h1 hinj h0' h1' hinj').1
  have hband s x y : energyBand D s (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (energyBand X s x, energyBand X' s y) := apply_toLp_of_comp
    (ContinuousLinearMap.cfc_real_comp_of_comp_eq hsa (.of_nonneg h0) (comp_inlL hD)
      (Set.indicator (Set.Ici s) 1))
    (ContinuousLinearMap.cfc_real_comp_of_comp_eq hsa (.of_nonneg h0') (comp_inrL hD)
      (Set.indicator (Set.Ici s) 1)) x y
  have hBt' := ContinuousLinearMap.adjoint_toLp_of_lower hBt
  constructor
  · refine ContinuousLinearMap.norm_eq_of_lower fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hband, hBt, sub_apply, one_apply_eq_self, map_zero,
      ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  · refine ContinuousLinearMap.norm_eq_of_upper fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hband, hBt', sub_apply, one_apply_eq_self, map_zero,
      ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]

end Finite

end CftAnyons
