/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.TraceInBases.Basic

/-! # Basis independence of the trace

For an operator of finite extended trace norm, the sum of its diagonal
entries converges absolutely in every Hilbert basis, is bounded by the
extended trace norm, and does not depend on the basis, even after
conjugation by an isometry into another Hilbert space.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexOrder
open Filter

namespace CftAnyons

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

omit [CompleteSpace H] in
/-- Two mutually orthogonal orthonormal families join to an orthonormal
family over the disjoint union of their index types. -/
private theorem orthonormal_sum_elim_of_orthogonal {ι₁ ι₂ : Type*} {e₁ : ι₁ → H} {e₂ : ι₂ → H}
    (h₁ : Orthonormal ℂ e₁) (h₂ : Orthonormal ℂ e₂)
    (horth : ∀ i j, ⟪e₁ i, e₂ j⟫_ℂ = 0) : Orthonormal ℂ (Sum.elim e₁ e₂) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  cases a with
  | inl i =>
      cases b with
      | inl j =>
          change ⟪e₁ i, e₁ j⟫_ℂ = if Sum.inl i = Sum.inl j then 1 else 0
          rw [orthonormal_iff_ite.mp h₁ i j]
          by_cases h : i = j <;> simp [h]
      | inr j =>
          change ⟪e₁ i, e₂ j⟫_ℂ = if Sum.inl i = Sum.inr j then 1 else 0
          rw [horth i j]
          simp
  | inr i =>
      cases b with
      | inl j =>
          have h0 : ⟪e₂ i, e₁ j⟫_ℂ = 0 := by
            rw [← inner_conj_symm, horth j i]
            simp
          change ⟪e₂ i, e₁ j⟫_ℂ = if Sum.inr i = Sum.inl j then 1 else 0
          rw [h0]
          simp
      | inr j =>
          change ⟪e₂ i, e₂ j⟫_ℂ = if Sum.inr i = Sum.inr j then 1 else 0
          rw [orthonormal_iff_ite.mp h₂ i j]
          by_cases h : i = j <;> simp [h]

/-- The diagonal sum of a finite sum of rank-one operators, without an
isometry. -/
private theorem summable_inner_sum_rankOne {κ ι : Type*} [Fintype ι]
    (b : HilbertBasis κ ℂ H) (u w : ι → H) :
    Summable (fun n ↦ ⟪b n, (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) (b n)⟫_ℂ) ∧
      ∑' n, ⟪b n, (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) (b n)⟫_ℂ =
        ∑ j, ⟪w j, u j⟫_ℂ := by
  have h := summable_inner_isometry_sum_rankOne (LinearIsometry.id : H →ₗᵢ[ℂ] H) b u w
  have hop : (LinearIsometry.id : H →ₗᵢ[ℂ] H).toContinuousLinearMap ∘L
        (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) ∘L
        ContinuousLinearMap.adjoint (LinearIsometry.id : H →ₗᵢ[ℂ] H).toContinuousLinearMap =
      ∑ j, InnerProductSpace.rankOne ℂ (u j) (w j) := by
    simp [ContinuousLinearMap.adjoint_id]
  rwa [hop] at h

/-- Cut-off: an operator of finite extended trace norm differs from a
finite sum of rank-one operators by an operator of arbitrarily small
extended trace norm, by compression to the orthogonal complements of the
spans of a near-optimal pair of testing families. -/
private theorem exists_cutoff (T : H →L[ℂ] H) (hT : extendedTraceNorm T ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : H →L[ℂ] H) (n : ℕ) (u w : Fin n ⊕ Fin n → H),
      extendedTraceNorm R ≤ ENNReal.ofReal ε ∧
        T = R + ∑ j, InnerProductSpace.rankOne ℂ (u j) (w j) := by
  classical
  set C : ℝ := (extendedTraceNorm T).toReal with hCdef
  have hCeq : ENNReal.ofReal C = extendedTraceNorm T := ENNReal.ofReal_toReal hT
  have hCnn : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨n, e, f, he, hf, hnear⟩ : ∃ (n : ℕ) (e f : Fin n → H),
      Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ C ≤ (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) + ε := by
    by_cases hCε : C ≤ ε
    · refine ⟨0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, by simpa using hCε⟩ <;>
        · rw [orthonormal_iff_ite]
          intro i
          exact i.elim0
    · have hεC : ε < C := lt_of_not_ge hCε
      have key : ¬ ∀ (n : ℕ) (e f : Fin n → H), Orthonormal ℂ e → Orthonormal ℂ f →
          (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ) ≤ ENNReal.ofReal (C - ε) := by
        intro hall
        have hle := extendedTraceNorm_le_of_testSum_le T hall
        rw [← hCeq] at hle
        have hle' : C ≤ C - ε :=
          (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hεC.le)).mp hle
        linarith
      push Not at key
      obtain ⟨n, e, f, he, hf, hgt⟩ := key
      refine ⟨n, e, f, he, hf, ?_⟩
      by_contra hle
      have hlt : (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) + ε < C := lt_of_not_ge hle
      have hle2 : ENNReal.ofReal (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) ≤ ENNReal.ofReal (C - ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      rw [← sum_eNorm_eq_ofReal] at hle2
      exact (not_le_of_gt hgt) hle2
  set E : Submodule ℂ H := Submodule.span ℂ (Set.range e) with hEdef
  set G : Submodule ℂ H := Submodule.span ℂ (Set.range f) with hGdef
  have hfinE : FiniteDimensional ℂ E :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hcompE : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hfinG : FiniteDimensional ℂ G :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  have hcompG : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  set ι : Eᗮ →ₗᵢ[ℂ] H := Eᗮ.subtypeₗᵢ with hιdef
  set j : Gᗮ →ₗᵢ[ℂ] H := Gᗮ.subtypeₗᵢ with hjdef
  set T' : Eᗮ →L[ℂ] Gᗮ :=
    ContinuousLinearMap.adjoint j.toContinuousLinearMap ∘L T ∘L ι.toContinuousLinearMap with
    hT'def
  set PF : H →L[ℂ] H := ∑ k, InnerProductSpace.rankOne ℂ (f k) (f k) with hPFdef
  set PE : H →L[ℂ] H := ∑ k, InnerProductSpace.rankOne ℂ (e k) (e k) with hPEdef
  set Q : H →L[ℂ] H := 1 - PF with hQdef
  set Q' : H →L[ℂ] H := 1 - PE with hQ'def
  set R : H →L[ℂ] H := Q ∘L T ∘L Q' with hRdef
  have hPFapply : ∀ x : H, PF x = ∑ k, ⟪f k, x⟫_ℂ • f k := by
    intro x
    simp [hPFdef, sum_apply, InnerProductSpace.rankOne_apply]
  have hPEapply : ∀ x : H, PE x = ∑ k, ⟪e k, x⟫_ℂ • e k := by
    intro x
    simp [hPEdef, sum_apply, InnerProductSpace.rankOne_apply]
  have hQ : Q = j.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint j.toContinuousLinearMap := by
    ext x
    have h1 : (j.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint j.toContinuousLinearMap) x =
        x - ∑ k, ⟪f k, x⟫_ℂ • f k := by
      rw [hjdef, subtype_comp_adjoint_eq_starProjection, Submodule.starProjection_orthogonal_val,
        starProjection_span_range_eq_sum hf x]
    rw [h1]
    simp [hQdef, hPFapply x]
  have hQ' : Q' = ι.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint ι.toContinuousLinearMap := by
    ext x
    have h1 : (ι.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint ι.toContinuousLinearMap) x =
        x - ∑ k, ⟪e k, x⟫_ℂ • e k := by
      rw [hιdef, subtype_comp_adjoint_eq_starProjection, Submodule.starProjection_orthogonal_val,
        starProjection_span_range_eq_sum he x]
    rw [h1]
    simp [hQ'def, hPEapply x]
  have hT'bound : extendedTraceNorm T' ≤ ENNReal.ofReal ε := by
    refine extendedTraceNorm_le_of_testSum_le _ fun m e' f' he' hf' ↦ ?_
    set eH : Fin m → H := fun l ↦ ((e' l : Eᗮ) : H) with heHdef
    set fH : Fin m → H := fun l ↦ ((f' l : Gᗮ) : H) with hfHdef
    have heH : Orthonormal ℂ eH := by
      rw [orthonormal_iff_ite]
      intro a b
      have h := orthonormal_iff_ite.mp he' a b
      rwa [Eᗮ.coe_inner] at h
    have hfH : Orthonormal ℂ fH := by
      rw [orthonormal_iff_ite]
      intro a b
      have h := orthonormal_iff_ite.mp hf' a b
      rwa [Gᗮ.coe_inner] at h
    have horthE : ∀ k l, ⟪e k, eH l⟫_ℂ = 0 := by
      intro k l
      exact (Submodule.mem_orthogonal E (eH l)).mp (e' l).2 (e k)
        (Submodule.subset_span ⟨k, rfl⟩)
    have horthG : ∀ k l, ⟪f k, fH l⟫_ℂ = 0 := by
      intro k l
      exact (Submodule.mem_orthogonal G (fH l)).mp (f' l).2 (f k)
        (Submodule.subset_span ⟨k, rfl⟩)
    have hjoin := extendedTraceNorm_testSum_le_fintype T
      (orthonormal_sum_elim_of_orthogonal he heH horthE)
      (orthonormal_sum_elim_of_orthogonal hf hfH horthG)
    rw [Fintype.sum_sum_type] at hjoin
    have hinner' : ∀ l, ⟪f' l, T' (e' l)⟫_ℂ = ⟪fH l, T (eH l)⟫_ℂ := by
      intro l
      simp only [hT'def, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    have hnorm' : ∀ l, ‖⟪f' l, T' (e' l)⟫_ℂ‖ = ‖⟪fH l, T (eH l)⟫_ℂ‖ :=
      fun l ↦ by rw [hinner' l]
    rw [sum_eNorm_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrealjoin : (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) + ∑ l, ‖⟪f' l, T' (e' l)⟫_ℂ‖ ≤ C := by
      have hsumH : (∑ l, ‖⟪f' l, T' (e' l)⟫_ℂ‖) = ∑ l, ‖⟪fH l, T (eH l)⟫_ℂ‖ :=
        Finset.sum_congr rfl fun l _ ↦ hnorm' l
      rw [hsumH]
      have hjoin2 : ENNReal.ofReal ((∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) +
          ∑ l, ‖⟪fH l, T (eH l)⟫_ℂ‖) ≤ ENNReal.ofReal C := by
        rw [hCeq, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          (Finset.sum_nonneg fun l _ ↦ norm_nonneg _), ← sum_eNorm_eq_ofReal,
          ← sum_eNorm_eq_ofReal]
        exact hjoin
      exact (ENNReal.ofReal_le_ofReal_iff hCnn).mp hjoin2
    linarith
  have hRfactor : R =
      j.toContinuousLinearMap ∘L T' ∘L ContinuousLinearMap.adjoint ι.toContinuousLinearMap := by
    rw [hRdef, hQ, hQ']
    simp only [hT'def, ContinuousLinearMap.comp_assoc]
  have hRbound : extendedTraceNorm R ≤ ENNReal.ofReal ε := by
    rw [hRfactor, extendedTraceNorm_isometry_comp T' j ι]
    exact hT'bound
  refine ⟨R, n, Sum.elim f (fun k ↦ Q (T (e k))),
    Sum.elim (fun k ↦ ContinuousLinearMap.adjoint T (f k)) e, hRbound, ?_⟩
  have hsum : (∑ j_1 : Fin n ⊕ Fin n, InnerProductSpace.rankOne ℂ
        (Sum.elim f (fun k ↦ Q (T (e k))) j_1)
        (Sum.elim (fun k ↦ ContinuousLinearMap.adjoint T (f k)) e j_1)) =
      (∑ k, InnerProductSpace.rankOne ℂ (f k) (ContinuousLinearMap.adjoint T (f k))) +
        ∑ k, InnerProductSpace.rankOne ℂ (Q (T (e k))) (e k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hsum]
  ext x
  have hL1x : (∑ k, InnerProductSpace.rankOne ℂ (f k)
        (ContinuousLinearMap.adjoint T (f k))) x = PF (T x) := by
    rw [sum_apply, hPFapply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  have hL2x : (∑ k, InnerProductSpace.rankOne ℂ (Q (T (e k))) (e k)) x = Q (T (PE x)) := by
    rw [sum_apply, hPEapply x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [InnerProductSpace.rankOne_apply, map_smul, map_smul]
  have hQapply : ∀ z : H, Q z = z - PF z := fun z ↦ by simp [hQdef]
  have hQ'apply : ∀ z : H, Q' z = z - PE z := fun z ↦ by simp [hQ'def]
  have hRx : R x = Q (T (Q' x)) := rfl
  simp only [add_apply]
  rw [hL1x, hL2x, hRx, hQ'apply x, map_sub, hQapply, hQapply, map_sub]
  abel

/-- The diagonal sum of a sum of two operators with summable diagonals. -/
private theorem tsum_inner_add {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} (c : HilbertBasis ι ℂ K) (A B : K →L[ℂ] K)
    (hA : Summable (fun n ↦ ⟪c n, A (c n)⟫_ℂ)) (hB : Summable (fun n ↦ ⟪c n, B (c n)⟫_ℂ)) :
    (∑' n, ⟪c n, (A + B) (c n)⟫_ℂ) =
      (∑' n, ⟪c n, A (c n)⟫_ℂ) + ∑' n, ⟪c n, B (c n)⟫_ℂ := by
  have hp : ∀ n, ⟪c n, (A + B) (c n)⟫_ℂ = ⟪c n, A (c n)⟫_ℂ + ⟪c n, B (c n)⟫_ℂ := by
    intro n
    simp [inner_add_right]
  rw [tsum_congr hp]
  exact (hA.hasSum.add hB.hasSum).tsum_eq

/-- The diagonal of an operator of finite extended trace norm is summable
in every Hilbert basis, bounded by the extended trace norm, and unchanged
under conjugation by an isometry. `module: trace-in-bases.trace` -/
theorem summable_inner_of_extendedTraceNorm {κ κ' : Type*} (T : H →L[ℂ] H)
    (hT : extendedTraceNorm T ≠ ⊤) (b : HilbertBasis κ ℂ H) (V : H →ₗᵢ[ℂ] H')
    (b' : HilbertBasis κ' ℂ H') :
    Summable (fun n ↦ ⟪b n, T (b n)⟫_ℂ) ∧
    ‖∑' n, ⟪b n, T (b n)⟫_ℂ‖ₑ ≤ extendedTraceNorm T ∧
    Summable (fun n ↦ ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) ∧
    ∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ =
      ∑' n, ⟪b n, T (b n)⟫_ℂ := by
  classical
  obtain ⟨hs1, hb1, -⟩ := summable_inner_hilbertBasis T hT b
  have hTne : extendedTraceNorm (V.toContinuousLinearMap ∘L T ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) ≠ ⊤ := by
    rw [extendedTraceNorm_isometry_comp T V V]
    exact hT
  obtain ⟨hs2, -, -⟩ := summable_inner_hilbertBasis _ hTne b'
  have hbound : ∀ (S : H →L[ℂ] H), extendedTraceNorm S ≠ ⊤ →
      ‖∑' n, ⟪b n, S (b n)⟫_ℂ‖ ≤ (extendedTraceNorm S).toReal ∧
        ‖∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L S ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ‖ ≤
          (extendedTraceNorm S).toReal := by
    intro S hS
    refine ⟨(summable_inner_hilbertBasis S hS b).2.2, ?_⟩
    have hS' : extendedTraceNorm (V.toContinuousLinearMap ∘L S ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) ≠ ⊤ := by
      rw [extendedTraceNorm_isometry_comp S V V]
      exact hS
    have h2 := (summable_inner_hilbertBasis _ hS' b').2.2
    rwa [extendedTraceNorm_isometry_comp S V V] at h2
  refine ⟨hs1, hb1, hs2, ?_⟩
  have hzero : ‖(∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) -
      ∑' n, ⟪b n, T (b n)⟫_ℂ‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨R, n, u, w, hR, hTR⟩ := exists_cutoff T hT (show (0 : ℝ) < ε / 2 by linarith)
    set L : H →L[ℂ] H := ∑ j, InnerProductSpace.rankOne ℂ (u j) (w j) with hLdef
    have hTR' : T = R + L := hTR
    have hRfin : extendedTraceNorm R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
    have hRreal : (extendedTraceNorm R).toReal ≤ ε / 2 := by
      have h := (ENNReal.toReal_le_toReal hRfin ENNReal.ofReal_ne_top).mpr hR
      rwa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 2)] at h
    have hsR : Summable (fun n ↦ ⟪b n, R (b n)⟫_ℂ) :=
      (summable_inner_hilbertBasis R hRfin b).1
    have hsL : Summable (fun n ↦ ⟪b n, L (b n)⟫_ℂ) ∧
        (∑' n, ⟪b n, L (b n)⟫_ℂ) = ∑ j, ⟪w j, u j⟫_ℂ :=
      summable_inner_sum_rankOne b u w
    have hτ : (∑' n, ⟪b n, T (b n)⟫_ℂ) =
        (∑' n, ⟪b n, R (b n)⟫_ℂ) + ∑ j, ⟪w j, u j⟫_ℂ := by
      calc (∑' n, ⟪b n, T (b n)⟫_ℂ) = ∑' n, ⟪b n, (R + L) (b n)⟫_ℂ := by
            rw [hTR']
        _ = (∑' n, ⟪b n, R (b n)⟫_ℂ) + ∑' n, ⟪b n, L (b n)⟫_ℂ :=
            tsum_inner_add b R L hsR hsL.1
        _ = (∑' n, ⟪b n, R (b n)⟫_ℂ) + ∑ j, ⟪w j, u j⟫_ℂ := by rw [hsL.2]
    have hVRfin : extendedTraceNorm (V.toContinuousLinearMap ∘L R ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) ≠ ⊤ := by
      rw [extendedTraceNorm_isometry_comp R V V]
      exact hRfin
    have hsVR : Summable (fun n ↦ ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) :=
      (summable_inner_hilbertBasis _ hVRfin b').1
    have hsVL : Summable (fun n ↦ ⟪b' n, (V.toContinuousLinearMap ∘L L ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) ∧
        (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L L ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) =
          ∑ j, ⟪w j, u j⟫_ℂ :=
      summable_inner_isometry_sum_rankOne V b' u w
    have hop : V.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap =
        (V.toContinuousLinearMap ∘L R ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap) +
          V.toContinuousLinearMap ∘L L ∘L
            ContinuousLinearMap.adjoint V.toContinuousLinearMap := by
      rw [hTR']
      ext x
      simp [ContinuousLinearMap.comp_apply]
    have hτ' : (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) =
        (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) +
          ∑ j, ⟪w j, u j⟫_ℂ := by
      calc (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
              ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) =
            ∑' n, ⟪b' n, ((V.toContinuousLinearMap ∘L R ∘L
                ContinuousLinearMap.adjoint V.toContinuousLinearMap) +
                V.toContinuousLinearMap ∘L L ∘L
                  ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ := by
            rw [hop]
        _ = (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
                ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) +
              ∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L L ∘L
                ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ :=
            tsum_inner_add b' _ _ hsVR hsVL.1
        _ = (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
                ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) +
              ∑ j, ⟪w j, u j⟫_ℂ := by rw [hsVL.2]
    have hdiff : (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) -
        ∑' n, ⟪b n, T (b n)⟫_ℂ =
        (∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) -
          ∑' n, ⟪b n, R (b n)⟫_ℂ := by
      rw [hτ, hτ']
      abel
    calc ‖(∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L T ∘L
            ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) -
          ∑' n, ⟪b n, T (b n)⟫_ℂ‖ =
          ‖(∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
            ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ) -
            ∑' n, ⟪b n, R (b n)⟫_ℂ‖ := by rw [hdiff]
      _ ≤ ‖∑' n, ⟪b' n, (V.toContinuousLinearMap ∘L R ∘L
            ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' n)⟫_ℂ‖ +
            ‖∑' n, ⟪b n, R (b n)⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 :=
          add_le_add ((hbound R hRfin).2.trans hRreal) ((hbound R hRfin).1.trans hRreal)
      _ = 0 + ε := by ring
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end CftAnyons
