/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # A commutator criterion for essential self-adjointness -/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace CftAnyons.LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def regularizer (Q : H →L[ℂ] H) (δ : ℝ) : H →L[ℂ] H :=
  Ring.inverse (Q + δ • 1)

private theorem regularizer_spec (Q : H →L[ℂ] H) (h0 : 0 ≤ Q) (δ : ℝ) (hδ : 0 < δ) :
    let S := regularizer Q δ
    let R := S * Q
    Commute S Q ∧ IsSelfAdjoint R ∧ ‖R‖ ≤ 1 ∧ ‖δ • S‖ ≤ 1 ∧
      (∀ x, R x + δ • S x = x) := by
  let f : ℝ → ℝ := fun t ↦ (t + δ)⁻¹
  have hQ := IsSelfAdjoint.of_nonneg h0
  have hpos (t : ℝ) (ht : t ∈ spectrum ℝ Q) : 0 ≤ t :=
    (algebraMap_le_iff_le_spectrum hQ).mp (by simpa using h0) t ht
  have hf : ContinuousOn f (spectrum ℝ Q) :=
    (continuous_id.add continuous_const).continuousOn.inv₀
      (fun t ht ↦ (add_pos_of_nonneg_of_pos (hpos t ht) hδ).ne')
  have hadd : cfc (fun t : ℝ ↦ t + δ) Q = Q + δ • 1 := by
    rw [show (fun t : ℝ ↦ t + δ) = (fun t ↦ id t + δ) from rfl,
      cfc_add_const δ id Q continuous_id.continuousOn hQ, cfc_id ℝ Q hQ,
      Algebra.algebraMap_eq_smul_one]
  have hmul : cfc f Q * (Q + δ • 1) = 1 := by
    rw [← hadd, ← cfc_mul _ _ Q hf (by fun_prop), ← cfc_const_one (R := ℝ) (a := Q)]
    exact cfc_congr fun t ht ↦ inv_mul_cancel₀ (add_pos_of_nonneg_of_pos (hpos t ht) hδ).ne'
  have hu : IsUnit (Q + δ • 1) := by
    rw [← hadd]
    exact (isUnit_cfc_iff _ _ (by fun_prop) hQ).2
      (fun t ht ↦ (add_pos_of_nonneg_of_pos (hpos t ht) hδ).ne')
  change Commute (regularizer Q δ) Q ∧ _
  have hS : regularizer Q δ = cfc f Q := calc
    regularizer Q δ = (cfc f Q * (Q + δ • 1)) * regularizer Q δ := by rw [hmul, one_mul]
    _ = cfc f Q := by rw [mul_assoc, regularizer, Ring.mul_inverse_cancel _ hu, mul_one]
  have hcomm : Commute (regularizer Q δ) Q := by
    rw [hS]
    simpa only [cfc_id ℝ Q hQ] using (cfc_commute_cfc f (id : ℝ → ℝ) Q)
  have hR : regularizer Q δ * Q = cfc (fun t ↦ f t * t) Q := by
    rw [hS]
    calc
      cfc f Q * Q = cfc f Q * cfc (id : ℝ → ℝ) Q := congrArg (cfc f Q * ·) (cfc_id ℝ Q hQ).symm
      _ = cfc (fun t ↦ f t * t) Q := (cfc_mul f id Q hf continuous_id.continuousOn).symm
  have hSδ : δ • regularizer Q δ = cfc (fun t ↦ δ * f t) Q := by
    rw [hS, cfc_const_mul _ _ _ hf]
  have hunit := Ring.inverse_mul_cancel _ hu
  refine ⟨hcomm, hR ▸ IsSelfAdjoint.cfc, ?_, ?_, ?_⟩
  · rw [hR]
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have htδ := add_pos_of_nonneg_of_pos (hpos t ht) hδ
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr htδ.le) (hpos t ht)),
      show f t * t = t / (t + δ) by simp [f, div_eq_mul_inv, mul_comm]]
    exact (div_le_one htδ).2 (le_add_of_nonneg_right hδ.le)
  · rw [hSδ]
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have htδ := add_pos_of_nonneg_of_pos (hpos t ht) hδ
    rw [Real.norm_of_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr htδ.le))]
    exact (div_le_one htδ).2 (le_add_of_nonneg_left (hpos t ht))
  · intro x
    have h := DFunLike.congr_fun hunit x
    simpa only [mul_add, mul_smul_comm, mul_one, add_apply, smul_apply, one_apply_eq_self,
      regularizer] using h

private theorem tendsto_regularizer (Q : H →L[ℂ] H) (h0 : 0 ≤ Q) (hQ : DenseRange Q) (y : H) :
    Tendsto (fun δ : ℝ ↦ (regularizer Q δ * Q) y) (𝓝[>] 0) (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hQ y (ε / 2) (half_pos hε)
  have hc : Continuous (fun δ : ℝ ↦ δ * ‖x‖) := by fun_prop
  have hl : Tendsto (fun δ : ℝ ↦ δ * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hl.eventually (eventually_lt_nhds (half_pos hε))] with δ hδ hsmall
  have hδ' : 0 < δ := hδ
  let S := regularizer Q δ
  let R := S * Q
  obtain ⟨_, _, hR, hS, hsum⟩ := regularizer_spec Q h0 δ hδ'
  have herr : ‖(δ • S) (y - Q x)‖ ≤ ‖y - Q x‖ := by
    simpa only [one_mul] using (δ • S).le_of_opNorm_le hS (y - Q x)
  have hRx : ‖R x‖ ≤ ‖x‖ := by simpa only [one_mul] using R.le_of_opNorm_le hR x
  have he : R y - y = -((δ • S) (y - Q x) + δ • R x) := by
    rw [map_sub]
    change R y - y = -(δ • S y - δ • R x + δ • R x)
    rw [sub_add_cancel, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, hsum y, sub_self]
  change dist (R y) y < ε
  rw [dist_eq_norm, he, norm_neg]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg hδ'.le]
  rw [dist_eq_norm] at hx
  linarith [mul_le_mul_of_nonneg_left hRx hδ'.le]

/-- A symmetric operator on an invariant core with a first-order commutator bound is essentially
self-adjoint. Its closure contains the range of the bounded reference inverse and satisfies the
original relative bound there. `module: commutator-criterion.essentially_selfadjoint` -/
theorem isSelfAdjoint_closure_of_commutator_bound (Q : H →L[ℂ] H) (h0 : 0 ≤ Q)
    (hinj : Function.Injective Q) (B : H →ₗ.[ℂ] H)
    (hcore : ∀ y, ∀ ε > 0, ∃ x, Q x ∈ B.domain ∧ ‖x - y‖ < ε)
    (hQ : B.domain ≤ LinearMap.range (Q : H →ₗ[ℂ] H))
    (hP : ∀ x, Q x ∈ B.domain → x ∈ B.domain)
    (hres : ∀ δ : ℝ, 0 < δ → ∀ x ∈ B.domain, (Ring.inverse (Q + δ • 1) * Q) x ∈ B.domain)
    (hsymm : ∀ x y : B.domain, ⟪B x, (y : H)⟫_ℂ = ⟪(x : H), B y⟫_ℂ)
    (hBP : ∀ x : B.domain, B x ∈ LinearMap.range (Q : H →ₗ[ℂ] H))
    (C : ℝ) (hC : ∀ x (hx : Q x ∈ B.domain) (v : H), Q v = B ⟨Q x, hx⟩ →
      ‖B ⟨Q x, hx⟩‖ + ‖v - B ⟨x, hP x hx⟩‖ ≤ C * ‖x‖) :
    IsSelfAdjoint B.closure ∧ LinearMap.range (Q : H →ₗ[ℂ] H) ≤ B.closure.domain ∧
      ∀ x (hx : Q x ∈ B.closure.domain), ‖B.closure ⟨Q x, hx⟩‖ ≤ C * ‖x‖ := by
  let E := B.domain.comap Q.toLinearMap
  let e := E.subtype
  let q := (Q.toLinearMap.comp e).codRestrict B.domain (fun x ↦ x.prop)
  let j : E →ₗ[ℂ] B.domain := Submodule.inclusion (fun x (hx : Q x ∈ B.domain) ↦ hP x hx)
  let b := B.toFun.comp q
  let inv := (LinearEquiv.ofInjective Q.toLinearMap hinj).symm.toLinearMap
  let k := inv.comp (b.codRestrict _ (fun x ↦ hBP (q x))) - B.toFun.comp j
  have he : DenseRange e := by
    refine Metric.denseRange_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨y, hy, hε'⟩ := hcore x ε hε
    exact ⟨⟨y, hy⟩, by simpa [e, dist_eq_norm, norm_sub_rev] using hε'⟩
  have hQsymm (x y : H) : ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ :=
    (IsSelfAdjoint.of_nonneg h0).isSymmetric x y
  have hQr := IsSelfAdjoint.denseRange_of_injective (IsSelfAdjoint.of_nonneg h0) hinj
  have hd : Dense (B.domain : Set H) := he.mono (by rintro _ ⟨x, rfl⟩; exact (j x).prop)
  have hsymm' : B.IsFormalAdjoint B := hsymm
  have hle := hsymm'.le_adjoint hd
  have hc := (B.adjoint_isClosed hd).isClosable.leIsClosable hle
  have hclle : B.closure ≤ B.adjoint := by
    apply LinearPMap.le_of_le_graph
    rw [← hc.graph_closure_eq_closure_graph]
    exact (B.adjoint_isClosed hd).closure_subset_iff.mpr (LinearPMap.le_graph_of_le hle)
  have hinv (t : E) : Q (inv ⟨b t, hBP (q t)⟩) = b t :=
    LinearEquiv.ofInjective_symm_apply Q.toLinearMap (h := hinj) ⟨b t, hBP (q t)⟩
  have hQk (t : E) : Q (k t) = b t - Q (B (j t)) := by
    change Q (inv ⟨b t, hBP (q t)⟩ - B (j t)) = _
    rw [map_sub, hinv]
  have hbk (t : E) : ‖b t‖ + ‖k t‖ ≤ C * ‖e t‖ := by
    exact hC t t.prop _ (hinv t)
  have hb (t : E) : ‖b t‖ ≤ C * ‖e t‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hbk t)
  have hk (t : E) : ‖k t‖ ≤ C * ‖e t‖ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hbk t)
  let F := b.extendOfNorm e
  let K := k.extendOfNorm e
  have hF (t : E) : F (e t) = b t := LinearMap.extendOfNorm_eq he ⟨C, hb⟩ t
  have hK (t : E) : K (e t) = k t := LinearMap.extendOfNorm_eq he ⟨C, hk⟩ t
  have hgraph (t : H) : (Q t, F t) ∈ B.closure.graph := by
    have hclosed : IsClosed {t : H | (Q t, F t) ∈ B.closure.graph} :=
      hc.closure_isClosed.preimage (by fun_prop)
    apply hclosed.closure_subset_iff.mpr _ (he t)
    rintro _ ⟨u, rfl⟩
    change (Q (e u), F (e u)) ∈ B.closure.graph
    rw [hF]
    exact LinearPMap.le_graph_of_le B.le_closure (B.mem_graph (q u))
  have hskew (x y : H) : ⟪Q x, K y⟫_ℂ = -⟪K x, Q y⟫_ℂ := by
    refine he.induction_on₂ (p := fun x y ↦ ⟪Q x, K y⟫_ℂ = -⟪K x, Q y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro x y
    rw [hK, hK]
    change ⟪Q x, k y⟫_ℂ = -⟪k x, Q y⟫_ℂ
    rw [hQsymm (x : H) (k y), ← hQsymm (k x) (y : H),
      hQk, hQk, inner_sub_right, inner_sub_left, ← hQsymm (x : H) (B (j y))]
    change ⟪(j x : H), B (q y)⟫_ℂ - ⟪(q x : H), B (j y)⟫_ℂ =
      -(⟪B (q x), (j y : H)⟫_ℂ - ⟪Q (B (j x)), (y : H)⟫_ℂ)
    rw [hQsymm (B (j x)) y]
    have hxy : ⟪B (j x), Q (y : H)⟫_ℂ = ⟪(j x : H), B (q y)⟫_ℂ := hsymm (j x) (q y)
    rw [hsymm (q x) (j y), hxy]
    abel
  have hcomm (δ : ℝ) (hδ : 0 < δ) (t : E) :
      let S := regularizer Q δ
      let R := S * Q
      F (R t) - R (b t) = δ • R (K (R t)) := by
    let S := regularizer Q δ
    let R := S * Q
    obtain ⟨hSQ, _, _, _, hsum⟩ := regularizer_spec Q h0 δ hδ
    have hRQ : Commute R Q := hSQ.mul_left (Commute.refl Q)
    have ht : R (Q (t : H)) = Q (R (t : H)) := DFunLike.congr_fun hRQ.eq (t : H)
    have ht' : Q (R t) ∈ B.domain := ht ▸ hres δ hδ (Q t) t.prop
    let u : E := ⟨R t, ht'⟩
    have hu : (u : H) + δ • S (t : H) = t := hsum t
    have hv : (Q (u : H) + δ • (u : H)) = Q (t : H) := by
      calc
        _ = Q ((u : H) + δ • S (t : H)) := by
          rw [map_add, show Q (δ • S (t : H)) = δ • Q (S (t : H)) from
            (Q.restrictScalars ℝ).map_smul δ _]
          rw [show Q (S (t : H)) = (u : H) from (DFunLike.congr_fun hSQ.eq (t : H)).symm]
        _ = Q (t : H) := congrArg Q hu
    have hqt : q t = q u + (δ : ℂ) • j u := Subtype.ext hv.symm
    have hbt : b t = b u + δ • B (j u) := by
      change B.toFun (q t) = _
      rw [hqt, map_add, map_smul]
      rfl
    change F (e u) - R (b t) = δ • R (K (e u))
    rw [hF, hK, show R (k u) = S (Q (k u)) from rfl, hQk, map_sub, hbt, map_add]
    change b u - (R (b u) + R (δ • B (j u))) = δ • (S (b u) - R (B (j u)))
    rw [show R (δ • B (j u)) = δ • R (B (j u)) from (R.restrictScalars ℝ).map_smul δ _,
      smul_sub, sub_add_eq_sub_sub]
    congr 1
    exact (eq_sub_of_add_eq' (hsum (b u))).symm
  have hAdj : B.adjoint ≤ B.closure := by
    apply LinearPMap.le_of_le_graph
    rintro ⟨y, w⟩ hyw
    have hpair := (Submodule.mem_adjoint_iff _ _).1
      ((B.adjoint_graph_eq_graph_adjoint hd) ▸ hyw)
    simp only [sub_eq_zero] at hpair
    change ∀ a b, (a, b) ∈ B.graph → ⟪b, y⟫_ℂ = ⟪a, w⟫_ℂ at hpair
    have hEq (δ : ℝ) (hδ : 0 < δ) :
        let S := regularizer Q δ
        let R := S * Q
        F (S y) = R w + δ • R (K (S y)) := by
      let S := regularizer Q δ
      let R := S * Q
      obtain ⟨hSQ, hRsa, _, _, _⟩ := regularizer_spec Q h0 δ hδ
      have hRsym (x y : H) : ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := hRsa.isSymmetric x y
      have hRQ : Commute R Q := hSQ.mul_left (Commute.refl Q)
      change F (S y) = R w + δ • R (K (S y))
      apply hd.eq_of_inner_right ℂ
      intro x hx
      obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp (hQ hx)
      let t' : E := ⟨t, hx⟩
      have ht : R (Q t) = Q (R t) := DFunLike.congr_fun hRQ.eq t
      have ht' : Q (R t) ∈ B.domain := ht ▸ hres δ hδ (Q t) hx
      let u : E := ⟨R t, ht'⟩
      have hu : Q (u : H) = R (Q t) := ht.symm
      have hy : Q (S y) = R y := (DFunLike.congr_fun hSQ.eq y).symm
      have hb₂ := hpair _ _ (B.mem_graph (q u))
      have hs := B.adjoint_isFormalAdjoint hd
      have hform : ⟪b t', Q (S y)⟫_ℂ = ⟪Q t, F (S y)⟫_ℂ := by
        obtain ⟨⟨_, hv⟩, rfl, hval⟩ := (LinearPMap.mem_graph_iff _).1
          (LinearPMap.le_graph_of_le hclle (hgraph (S y)))
        exact (hs.symm (q t') ⟨_, hv⟩).trans (congrArg (inner ℂ (Q t)) hval)
      have h₁ : ⟪b u, y⟫_ℂ = ⟪Q t, R w⟫_ℂ := by
        rw [← hRsym (Q t) w, ← hu]
        exact hb₂
      have h₂ : ⟪R (b t'), y⟫_ℂ = ⟪Q t, F (S y)⟫_ℂ := by
        rw [hRsym (b t') y, ← hy]
        exact hform
      have h₃ : ⟪δ • R (k u), y⟫_ℂ = -⟪Q t, δ • R (K (S y))⟫_ℂ := by
        change ⟪(δ : ℂ) • R (k u), y⟫_ℂ = -⟪Q t, (δ : ℂ) • R (K (S y))⟫_ℂ
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hRsym (k u) y, ← hy]
        have hsk : ⟪k u, Q (S y)⟫_ℂ = -⟪Q (u : H), K (S y)⟫_ℂ := by
          simpa only [show e u = (u : H) from rfl, ← hK u] using
            (neg_eq_iff_eq_neg.mpr (hskew (u : H) (S y))).symm
        rw [hsk, hu, hRsym (Q t) (K (S y)), mul_neg]
      have hreg := hcomm δ hδ t'
      change F (e u) - R (b t') = δ • R (K (e u)) at hreg
      rw [hF, hK] at hreg
      have hh := congrArg (fun v ↦ ⟪v, y⟫_ℂ) hreg
      rw [inner_sub_left, h₁, h₂, h₃] at hh
      rw [inner_add_right]
      linear_combination -hh
    have hlim (t : H) := tendsto_regularizer Q h0 hQr t
    have hsmall : Tendsto (fun δ : ℝ ↦
        ‖δ • (regularizer Q δ * Q) (K (regularizer Q δ y))‖) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (g := fun δ ↦ |C| * ‖y - (regularizer Q δ * Q) y‖) ?_
      · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
        have hδ' : 0 < δ := hδ
        let S := regularizer Q δ
        let R := S * Q
        obtain ⟨_, _, hR, _, hsum⟩ := regularizer_spec Q h0 δ hδ'
        have hKb := LinearMap.norm_extendOfNorm_apply_le he C hk (S y)
        change ‖δ • R (K (S y))‖ ≤ |C| * ‖y - R y‖
        have herr : y - R y = δ • S y := (eq_sub_of_add_eq' (hsum y)).symm
        rw [herr, norm_smul, norm_smul, Real.norm_of_nonneg hδ'.le]
        exact (mul_le_mul_of_nonneg_left
          ((R.le_of_opNorm_le hR _).trans (by simpa using hKb)) hδ'.le).trans (by
            rw [mul_left_comm]
            gcongr
            exact le_abs_self C)
      · simpa only [sub_self, norm_zero, mul_zero] using
          ((tendsto_const_nhds (x := y)).sub (hlim y)).norm.const_mul |C|
    have hlim₁ : Tendsto (fun δ : ℝ ↦ Q (regularizer Q δ y)) (𝓝[>] 0) (𝓝 y) := by
      apply (hlim y).congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
      exact DFunLike.congr_fun (regularizer_spec Q h0 δ hδ).1.eq y
    have hlim₂ : Tendsto (fun δ : ℝ ↦ F (regularizer Q δ y)) (𝓝[>] 0) (𝓝 w) := by
      rw [← add_zero w]
      apply ((hlim w).add (tendsto_zero_iff_norm_tendsto_zero.mpr hsmall)).congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
      exact (hEq δ hδ).symm
    exact hc.closure_isClosed.mem_of_tendsto (hlim₁.prodMk_nhds hlim₂)
      (Eventually.of_forall fun δ ↦ hgraph (regularizer Q δ y))
  have heq : B.adjoint = B.closure := le_antisymm hAdj hclle
  have hdcl : Dense (B.closure.domain : Set H) :=
    hd.mono (LinearPMap.domain_mono.monotone B.le_closure)
  have hadj : B.closure.adjoint = B.adjoint := by
    apply LinearPMap.eq_of_eq_graph
    rw [B.closure.adjoint_graph_eq_graph_adjoint hdcl, B.adjoint_graph_eq_graph_adjoint hd]
    ext ⟨x, y⟩
    simp only [Submodule.mem_adjoint_iff, sub_eq_zero]
    constructor
    · intro h a b hab
      exact h a b (LinearPMap.le_graph_of_le B.le_closure hab)
    · intro h a b hab
      have hclosed : IsClosed {u : H × H | ⟪u.2, x⟫_ℂ = ⟪u.1, y⟫_ℂ} := by
        apply isClosed_eq <;> fun_prop
      rw [← hc.graph_closure_eq_closure_graph] at hab
      exact hclosed.closure_subset_iff.mpr (fun ⟨a, b⟩ hab ↦ h a b hab) hab
  refine ⟨LinearPMap.isSelfAdjoint_def.mpr (hadj.trans heq), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨⟨_, ht⟩, rfl, _⟩ := (LinearPMap.mem_graph_iff _).1 (hgraph t)
    exact ht
  · intro t ht
    rw [B.closure.mem_graph_snd_inj (B.closure.mem_graph ⟨_, ht⟩) (hgraph t) rfl]
    exact LinearMap.norm_extendOfNorm_apply_le he C hb t

end CftAnyons.LinearPMap
