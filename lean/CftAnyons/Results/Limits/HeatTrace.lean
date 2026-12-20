/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.TraceInBases
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Heat times converging bounded operators converges in trace norm

In a heat limit, let `W θ i` converge to `w θ` in full output, uniformly in `θ`. Then the
embedded products of `W θ i` with the stage heat, in either order, converge to the embedded
products of `w θ` with the limit heat in extended trace norm, uniformly in `θ`. Hence the traces
of `P.heat i ∘L W θ i` converge, uniformly in `θ`, to the trace of `P.limitHeat ∘L w θ` in any
Hilbert basis.

The limit heat `X` is split by an energy band `p` into `X (1 - p)`, of small extended trace norm,
and `X p`, which is tested on the finitely many vectors `X v k` for an orthonormal basis `v` of
the range of `p`. The order with the heat on the left is the adjoint statement.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section General

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem enorm_le_ofReal {V : Type*} [SeminormedAddCommGroup V] {x : V} {r : ℝ}
    (h : ‖x‖ ≤ r) : ‖x‖ₑ ≤ ENNReal.ofReal r := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

omit [CompleteSpace E] [CompleteSpace F] in
private theorem enorm_isometry_le_one (V : E →ₗᵢ[ℂ] F) : ‖V.toContinuousLinearMap‖ₑ ≤ 1 := by
  simpa using enorm_le_ofReal V.opNorm_toContinuousLinearMap_le_one

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
private theorem enorm_comp_le_of_le (S : F →L[ℂ] H) (T : E →L[ℂ] F) {a b : ℝ≥0∞}
    (hS : ‖S‖ₑ ≤ a) (hT : ‖T‖ₑ ≤ b) : ‖S ∘L T‖ₑ ≤ a * b := by
  refine le_trans ?_ (mul_le_mul' hS hT)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (S.opNorm_comp_le T)

private theorem enorm_adjoint_isometry_le_one (V : E →ₗᵢ[ℂ] F) :
    ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap‖ₑ ≤ 1 := by
  have h : ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact V.opNorm_toContinuousLinearMap_le_one
  simpa using enorm_le_ofReal h

/-- The ideal property with a contraction on the right. -/
private theorem extendedTraceNorm_comp_comp_le_of_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [CompleteSpace E'] (A : F →L[ℂ] H) (T : E →L[ℂ] F) (B : E' →L[ℂ] E)
    {a : ℝ≥0∞} (hA : ‖A‖ₑ ≤ a) (hB : ‖B‖ₑ ≤ 1) :
    extendedTraceNorm (A ∘L T ∘L B) ≤ a * extendedTraceNorm T :=
  calc extendedTraceNorm (A ∘L T ∘L B) ≤ ‖A‖ₑ * extendedTraceNorm T * ‖B‖ₑ :=
        extendedTraceNorm_comp_comp_le A T B
    _ ≤ a * extendedTraceNorm T * 1 := by gcongr
    _ = a * extendedTraceNorm T := mul_one _

private theorem extendedTraceNorm_rankOne_le (u : F) (v : E) :
    extendedTraceNorm (InnerProductSpace.rankOne ℂ u v) ≤ ‖u‖ₑ * ‖v‖ₑ := by
  have hle : LinearMap.range (InnerProductSpace.rankOne ℂ u v).toLinearMap ≤
      Submodule.span ℂ {u} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨⟪v, x⟫_ℂ, by simp⟩
  have : FiniteDimensional ℂ (LinearMap.range (InnerProductSpace.rankOne ℂ u v).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  have h1 : Module.finrank ℂ (LinearMap.range (InnerProductSpace.rankOne ℂ u v).toLinearMap) ≤ 1 :=
    (Submodule.finrank_mono hle).trans (by simpa using finrank_span_le_card (R := ℂ) ({u} : Set F))
  have h2 : ‖InnerProductSpace.rankOne ℂ u v‖ₑ = ‖u‖ₑ * ‖v‖ₑ := by
    rw [← ofReal_norm, InnerProductSpace.norm_rankOne, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm]
  calc extendedTraceNorm (InnerProductSpace.rankOne ℂ u v)
      ≤ _ * ‖InnerProductSpace.rankOne ℂ u v‖ₑ := extendedTraceNorm_le_finrank_mul _
    _ ≤ 1 * (‖u‖ₑ * ‖v‖ₑ) := by
      rw [h2]
      gcongr
      exact_mod_cast h1
    _ = ‖u‖ₑ * ‖v‖ₑ := one_mul _

private theorem extendedTraceNorm_sum_le {n : ℕ} (T : Fin n → E →L[ℂ] F) :
    extendedTraceNorm (∑ k, T k) ≤ ∑ k, extendedTraceNorm (T k) := by
  induction n with
  | zero => simp [(extendedTraceNorm_isNorm (0 : E →L[ℂ] F) 0 0).2.2.2.2.2 rfl]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (extendedTraceNorm_isNorm _ _ 0).2.1.trans (by gcongr; exact ih _)

/-- An operator cut by a projection of finite rank is bounded in extended trace norm by its values
on an orthonormal basis of the range. -/
private theorem extendedTraceNorm_comp_projection_le (A : E →L[ℂ] F) {p : E →L[ℂ] E}
    (hp : IsStarProjection p) {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (LinearMap.range p.toLinearMap)) :
    extendedTraceNorm (A ∘L p) ≤ ∑ k, ‖A (v k)‖ₑ := by
  have hpv : ∀ k, p (v k : E) = v k := by
    intro k
    obtain ⟨y, hy⟩ := (v k).2
    have hy' : p y = v k := hy
    have h : (p * p) y = p y := by rw [hp.isIdempotentElem]
    rwa [mul_apply_eq_comp, hy'] at h
  have hadj : ContinuousLinearMap.adjoint p = p := hp.isSelfAdjoint
  have hsum : A ∘L p = ∑ k, InnerProductSpace.rankOne ℂ (A (v k)) (v k : E) := by
    ext x
    have hx := congrArg Subtype.val (v.sum_repr ⟨p x, LinearMap.mem_range_self p.toLinearMap x⟩)
    have hc : ∀ k, v.repr ⟨p x, LinearMap.mem_range_self p.toLinearMap x⟩ k =
        ⟪(v k : E), x⟫_ℂ := by
      intro k
      rw [v.repr_apply_apply, Submodule.coe_inner]
      change ⟪(v k : E), p x⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hpv]
    simp only [hc, Submodule.coe_sum, Submodule.coe_smul] at hx
    rw [ContinuousLinearMap.comp_apply, ← hx, map_sum, sum_apply]
    simp
  rw [hsum]
  refine (extendedTraceNorm_sum_le _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hv : ‖(v k : E)‖ₑ = 1 := by
    rw [← ofReal_norm, show ‖(v k : E)‖ = 1 from v.orthonormal.norm_eq_one k, ENNReal.ofReal_one]
  simpa [hv] using extendedTraceNorm_rankOne_le (A (v k)) (v k : E)

/-- The bound at one index: the difference of the embedded products is controlled by the difference
of the embedded heats, the tail of the limit heat, and finitely many vectors. -/
private theorem extendedTraceNorm_mul_heat_le (j : E →ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] F)
    (W Y : E →L[ℂ] E) (b X p : H →L[ℂ] H) {m : ℝ≥0∞} (hW : ‖W‖ₑ ≤ m) (hb : ‖b‖ₑ ≤ m)
    (hp : IsStarProjection p) {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ (LinearMap.range p.toLinearMap)) :
    extendedTraceNorm (j.toContinuousLinearMap ∘L W ∘L Y ∘L
          ContinuousLinearMap.adjoint j.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L b ∘L X ∘L
          ContinuousLinearMap.adjoint J.toContinuousLinearMap) ≤
      m * extendedTraceNorm (j.toContinuousLinearMap ∘L Y ∘L
          ContinuousLinearMap.adjoint j.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L X ∘L
          ContinuousLinearMap.adjoint J.toContinuousLinearMap) +
      (m + m) * extendedTraceNorm (X ∘L (1 - p)) +
      ∑ k, ‖j.toContinuousLinearMap (W (ContinuousLinearMap.adjoint j.toContinuousLinearMap
          (J.toContinuousLinearMap (X (v k))))) - J.toContinuousLinearMap (b (X (v k)))‖ₑ := by
  set V := j.toContinuousLinearMap with hV
  set U := J.toContinuousLinearMap with hU
  set V' := ContinuousLinearMap.adjoint V with hV'
  set U' := ContinuousLinearMap.adjoint U with hU'
  have hVV : ∀ x, V' (V x) = x := fun x ↦ DFunLike.congr_fun j.adjoint_comp_self x
  have nV : ‖V‖ₑ ≤ 1 := enorm_isometry_le_one j
  have nU : ‖U‖ₑ ≤ 1 := enorm_isometry_le_one J
  have nV' : ‖V'‖ₑ ≤ 1 := enorm_adjoint_isometry_le_one j
  have nU' : ‖U'‖ₑ ≤ 1 := enorm_adjoint_isometry_le_one J
  set D := V ∘L Y ∘L V' - U ∘L X ∘L U' with hD
  set Wh := V ∘L W ∘L V' with hWh
  set R := Wh ∘L U - U ∘L b with hR
  have nWh : ‖Wh‖ₑ ≤ m := by
    simpa using enorm_comp_le_of_le V _ nV (enorm_comp_le_of_le W V' hW nV')
  have nR : ‖R‖ₑ ≤ m + m := by
    refine eNorm_sub_le.trans (add_le_add ?_ ?_)
    · simpa using enorm_comp_le_of_le Wh U nWh nU
    · simpa using enorm_comp_le_of_le U b nU hb
  have hsplit : V ∘L W ∘L Y ∘L V' - U ∘L b ∘L X ∘L U' =
      Wh ∘L D ∘L ContinuousLinearMap.id ℂ F + R ∘L (X ∘L (1 - p)) ∘L U' +
        ContinuousLinearMap.id ℂ F ∘L ((R ∘L X) ∘L p) ∘L U' := by
    ext x
    simp [hWh, hD, hR, hVV]
    abel
  rw [hsplit]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add
    ((extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add ?_ ?_)) ?_)
  · exact extendedTraceNorm_comp_comp_le_of_le _ _ _ nWh
      (by simpa using enorm_le_ofReal (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := F)))
  · exact extendedTraceNorm_comp_comp_le_of_le _ _ _ nR nU'
  · refine (extendedTraceNorm_comp_comp_le_of_le _ _ _
      (by simpa using enorm_le_ofReal (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := F)))
      nU').trans ?_
    rw [one_mul]
    exact extendedTraceNorm_comp_projection_le (R ∘L X) hp v

/-- Both traces are computed in one Hilbert basis of the common space. -/
private theorem enorm_trace_sub_tsum_le [FiniteDimensional ℂ E] (j : E →ₗᵢ[ℂ] F)
    (J : H →ₗᵢ[ℂ] F) (S : E →L[ℂ] E) (T : H →L[ℂ] H) (hT : extendedTraceNorm T ≠ ⊤)
    {κ : Type*} (b : HilbertBasis κ ℂ H) :
    ‖LinearMap.trace ℂ E (S : E →ₗ[ℂ] E) - ∑' n, ⟪b n, T (b n)⟫_ℂ‖ₑ ≤
      extendedTraceNorm (j.toContinuousLinearMap ∘L S ∘L
          ContinuousLinearMap.adjoint j.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint J.toContinuousLinearMap) := by
  obtain ⟨s, g, -⟩ := exists_hilbertBasis ℂ F
  have hS : extendedTraceNorm S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) eNorm_ne_top)
      (extendedTraceNorm_le_finrank_mul S)
  let e := stdOrthonormalBasis ℂ E
  obtain ⟨-, -, hS1, hS2⟩ := summable_inner_of_extendedTraceNorm S hS e.toHilbertBasis j g
  obtain ⟨-, -, hT1, hT2⟩ := summable_inner_of_extendedTraceNorm T hT b J g
  have htr : LinearMap.trace ℂ E (S : E →ₗ[ℂ] E) =
      ∑' n, ⟪e.toHilbertBasis n, S (e.toHilbertBasis n)⟫_ℂ := by
    rw [LinearMap.trace_eq_sum_inner _ e, tsum_fintype]
    simp
  rw [htr, ← hS2, ← hT2, ← hS1.tsum_sub hT1]
  set A := j.toContinuousLinearMap ∘L S ∘L ContinuousLinearMap.adjoint j.toContinuousLinearMap
  set B := J.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap
  have hA : extendedTraceNorm A ≠ ⊤ := by
    refine ne_top_of_le_ne_top hS ?_
    simpa using extendedTraceNorm_comp_comp_le_of_le _ S _ (enorm_isometry_le_one j)
      (enorm_adjoint_isometry_le_one j)
  have hB : extendedTraceNorm B ≠ ⊤ := by
    refine ne_top_of_le_ne_top hT ?_
    simpa using extendedTraceNorm_comp_comp_le_of_le _ T _ (enorm_isometry_le_one J)
      (enorm_adjoint_isometry_le_one J)
  have hAB : extendedTraceNorm (A - B) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) ?_
    have h1 := (extendedTraceNorm_isNorm A ((-1 : ℂ) • B) 0).2.1
    rw [(extendedTraceNorm_isNorm B B (-1)).2.2.1] at h1
    simpa [sub_eq_add_neg] using h1
  simpa [inner_sub_right] using
    (summable_inner_of_extendedTraceNorm (A - B) hAB g LinearIsometry.id g).2.1

end General

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

private theorem sum_bounds_lt {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (n : ℕ) :
    M * (ε / (3 * (M + 1))) + (M + M) * (ε / (6 * (M + 1))) + n * (ε / (3 * (n + 1))) < ε := by
  have h1 : M * (ε / (3 * (M + 1))) < ε / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (M + M) * (ε / (6 * (M + 1))) < ε / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : n * (ε / (3 * (n + 1))) < ε / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The order with the heat on the right, from the uniform bound and the forward limits only. -/
private theorem HeatLimit.eventually_traceNorm_mul_heat_lt (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) {M : ℝ} (hB : ∀ θ i, ‖B θ i‖ ≤ M)
    (hb : ∀ θ, ‖b θ‖ ≤ M)
    (hlim : ∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
      ‖(P.emb i).toContinuousLinearMap (B θ i
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
            (P.limitEmb.toContinuousLinearMap ξ))) -
        P.limitEmb.toContinuousLinearMap (b θ ξ)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ θ,
      extendedTraceNorm
          ((P.emb i).toContinuousLinearMap ∘L B θ i ∘L P.heat i ∘L
              ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
            P.limitEmb.toContinuousLinearMap ∘L b θ ∘L P.limitHeat ∘L
              ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) <
        ENNReal.ofReal ε := by
  set m := max M 0
  have hm : 0 ≤ m := le_max_right _ _
  obtain ⟨s, hs, hsX, htail⟩ := exists_extendedTraceNorm_tail_lt P.limitHeat P.limitHeat_nonneg
    P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top (ε / (6 * (m + 1))) (by positivity)
  set p := energyBand P.limitHeat s
  have hp : IsStarProjection p := isStarProjection_energyBand P.limitHeat_nonneg hsX
  have : FiniteDimensional ℂ (LinearMap.range p.toLinearMap) :=
    (finite_spectrum_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
      P.extendedTraceNorm_limitHeat_ne_top s hs.1).2 hsX
  let v := stdOrthonormalBasis ℂ (LinearMap.range p.toLinearMap)
  set n := Module.finrank ℂ (LinearMap.range p.toLinearMap)
  have hvec := eventually_all.mpr fun k : Fin n ↦
    hlim (P.limitHeat (v k)) (ε / (3 * (n + 1))) (by positivity)
  have hheat := P.tendsto_extendedTraceNorm.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (show 0 < ε / (3 * (m + 1)) by positivity))
  filter_upwards [hvec, hheat] with i hi1 hi2 θ
  refine (extendedTraceNorm_mul_heat_le (P.emb i) P.limitEmb (B θ i) (P.heat i) (b θ)
    P.limitHeat p (enorm_le_ofReal ((hB θ i).trans (le_max_left M 0)))
    (enorm_le_ofReal ((hb θ).trans (le_max_left M 0))) hp v).trans_lt ?_
  calc _ ≤ ENNReal.ofReal m * ENNReal.ofReal (ε / (3 * (m + 1))) +
        (ENNReal.ofReal m + ENNReal.ofReal m) * ENNReal.ofReal (ε / (6 * (m + 1))) +
        ∑ _k : Fin n, ENNReal.ofReal (ε / (3 * (n + 1))) := by
        gcongr with k
        exact enorm_le_ofReal (hi1 k θ).le
    _ = ENNReal.ofReal (m * (ε / (3 * (m + 1))) + (m + m) * (ε / (6 * (m + 1))) +
        n * (ε / (3 * (n + 1)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_add hm hm, ← ENNReal.ofReal_mul hm,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (sum_bounds_lt hm hε n)

/-- In a heat limit, the embedded products of the heats with a family in full output convergence
converge, in both orders, in extended trace norm and uniformly in the parameter.
`module: heat-trace.limit` -/
theorem HeatLimit.tendsto_traceNorm_mul (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (W : Θ → ∀ i, K i →L[ℂ] K i) (w : Θ → 𝓗 →L[ℂ] 𝓗) (hW : P.FullOutput W w)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ θ,
      extendedTraceNorm
          ((P.emb i).toContinuousLinearMap ∘L W θ i ∘L P.heat i ∘L
              ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
            P.limitEmb.toContinuousLinearMap ∘L w θ ∘L P.limitHeat ∘L
              ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) < ENNReal.ofReal ε ∧
      extendedTraceNorm
          ((P.emb i).toContinuousLinearMap ∘L P.heat i ∘L W θ i ∘L
              ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
            P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L w θ ∘L
              ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) <
        ENNReal.ofReal ε := by
  obtain ⟨M, hM1, hM2⟩ := hW.bound
  have h1 := P.eventually_traceNorm_mul_heat_lt W w hM1 hM2 hW.tendsto hε
  have h2 := P.eventually_traceNorm_mul_heat_lt
    (fun θ i ↦ ContinuousLinearMap.adjoint (W θ i)) (fun θ ↦ ContinuousLinearMap.adjoint (w θ))
    (fun θ i ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hM1 θ i))
    (fun θ ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hM2 θ)) hW.tendsto_adjoint hε
  filter_upwards [h1, h2] with i hi1 hi2 θ
  refine ⟨hi1 θ, ?_⟩
  have hX : ContinuousLinearMap.adjoint P.limitHeat = P.limitHeat :=
    (IsSelfAdjoint.of_nonneg P.limitHeat_nonneg).adjoint_eq
  have hXi : ContinuousLinearMap.adjoint (P.heat i) = P.heat i :=
    (IsSelfAdjoint.of_nonneg (P.heat_nonneg i)).adjoint_eq
  have h := hi2 θ
  rw [← (extendedTraceNorm_isNorm 0 _ 0).2.2.2.1] at h
  simpa only [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hX,
    hXi, ContinuousLinearMap.comp_assoc] using h

/-- In a heat limit, for a family in full output convergence the trace of the limit heat times the
limit operator converges absolutely in every Hilbert basis, and the stage traces converge to it
uniformly in the parameter. `module: heat-trace.scalar` -/
theorem HeatLimit.tendsto_trace (P : HeatLimit l K G 𝓗) {κ : Type*} (b : HilbertBasis κ ℂ 𝓗)
    {Θ : Type*} (W : Θ → ∀ i, K i →L[ℂ] K i) (w : Θ → 𝓗 →L[ℂ] 𝓗) (hW : P.FullOutput W w) :
    (∀ θ, Summable fun n ↦ ⟪b n, (P.limitHeat ∘L w θ) (b n)⟫_ℂ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
      ‖LinearMap.trace ℂ (K i) ((P.heat i ∘L W θ i : K i →L[ℂ] K i) : K i →ₗ[ℂ] K i) -
        ∑' n, ⟪b n, (P.limitHeat ∘L w θ) (b n)⟫_ℂ‖ < ε := by
  have hfin : ∀ θ, extendedTraceNorm (P.limitHeat ∘L w θ) ≠ ⊤ := fun θ ↦ by
    have h := extendedTraceNorm_comp_comp_le (ContinuousLinearMap.id ℂ 𝓗) P.limitHeat (w θ)
    rw [ContinuousLinearMap.id_comp] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top
      P.extendedTraceNorm_limitHeat_ne_top) eNorm_ne_top) h
  refine ⟨fun θ ↦ (summable_inner_of_extendedTraceNorm _ (hfin θ) b LinearIsometry.id b).1,
    fun ε hε ↦ ?_⟩
  filter_upwards [P.tendsto_traceNorm_mul W w hW ε hε] with i hi θ
  have h := (enorm_trace_sub_tsum_le (P.emb i) P.limitEmb (P.heat i ∘L W θ i)
    (P.limitHeat ∘L w θ) (hfin θ) b).trans_lt (hi θ).2
  rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h

end CftAnyons
