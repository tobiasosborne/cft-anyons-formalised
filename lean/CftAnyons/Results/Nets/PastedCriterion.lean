/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BoundedArc
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.CircleDilations
import CftAnyons.Results.Nets.ShortArcExtension
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The criterion for sectors for a pasted representation

Module `pasted-criterion`. A locally normal family on all proper arcs that is a unitary conjugation
on one arc is one on every arc: a local implementer moves the arc into the given one, and it lies in
the algebra of a larger arc, so the family represents it. In a pasted representation the spatial
split gives the conjugation on a short arc in the core of a cell, because it absorbs the other
slots. No type III property, separability or Haag duality is used. -/

@[expose] public section

open Set
open scoped OnePoint

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

/-- One circle diffeomorphism, supported in a proper arc `P` that contains `K`, moves `K` into
`L`. -/
private theorem exists_circleDiffeo_map_le (K L : ProperArc) :
    ∃ (g : circleDiffeoGroup) (P : ProperArc),
      closure {p | g.val p ≠ p} ⊆ (P : Set (OnePoint ℝ)) ∧ K ≤ P ∧ K.map g.val ≤ L := by
  obtain ⟨a, b, hab, hb, rfl⟩ := K.exists_eq_ofTurnIoo
  -- A point `c` of `L` in the turn that starts at `a`; the dilation about `c` contracts `[a, v]`.
  obtain ⟨p, hp⟩ := L.isConnected.nonempty
  obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
  obtain ⟨c, hc, hct⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos t a
  rw [hct] at hp
  obtain ⟨v, hbv, hcv, hv⟩ : ∃ v, b ≤ v ∧ c ≤ v ∧ v < a + 1 :=
    ⟨max b c, le_max_left _ _, le_max_right _ _, max_lt hb hc.2⟩
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ, 0 < δ ∧ v + δ + δ < a + 1 :=
    ⟨(a + 1 - v) / 3, by linarith, by linarith⟩
  obtain ⟨F, h, -, -, hh, -, hdil, -, -, hsupp⟩ := exists_circleDiffeo_dilation
    (a := a - δ) (u := a) (c := c) (v := v) (b := v + δ) (by linarith) hc.1 hcv (by linarith)
    (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (L.isOpen.preimage continuous_circleTurnPoint) c hp
  let s : Ioc (0 : ℝ) 1 := ⟨min 1 (ε / 2), lt_min one_pos (by positivity), min_le_left _ _⟩
  have hs : s.val ≤ ε / 2 := min_le_right _ _
  refine ⟨h s, .ofTurnIoo (a - δ) (v + δ) (by linarith) (by linarith), hsupp s,
    image_mono (Ioo_subset_Ioo (by linarith) (by linarith)), ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [hh, hdil _ _ ⟨hx.1.le, hx.2.le.trans hbv⟩]
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos s.2.1]
  have hxc : |x - c| < 1 := abs_lt.2 ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
  nlinarith [s.2.1, abs_nonneg (x - c)]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- If a locally normal family on all proper arcs is a unitary conjugation on one arc, it is one on
every arc. `module: pasted-criterion.one_arc` -/
theorem CircleNet.IsLocallyNormalFamily.exists_equiv_of_arc
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    {L : ProperArc} {T : H ≃ₗᵢ[ℂ] K} (hT : ∀ a ∈ A.algebras L, π L a = T.conjStarAlgEquiv a)
    (J : ProperArc) : ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A.algebras J, π J a = V.conjStarAlgEquiv a := by
  obtain ⟨g, P, hg, hJP, hgL⟩ := exists_circleDiffeo_map_le J L
  have hUP : (U g : H →L[ℂ] H) ∈ A.algebras P := hU.local_mem g P hg
  have hP := h.rep P (mem_univ _)
  let V : unitary (K →L[ℂ] K) := ⟨π P (U g), hP.map_mem_unitary (U g).2 hUP⟩
  have hmap : J.map g.val ≤ P := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hn
    have hfix : g.val (g.val q) = g.val q := by
      by_contra hne
      exact hn (hg (subset_closure hne))
    exact hn ((g.val.injective hfix).symm ▸ hJP hq)
  refine ⟨((Unitary.linearIsometryEquiv (U g)).trans T).trans (Unitary.linearIsometryEquiv V).symm,
    fun a ha ↦ ?_⟩
  have haP := A.algebras.monotone hJP ha
  have hga := hU.conj_mem g ha
  -- On the larger arc `P` the family is multiplicative, on `L` it is the conjugation by `T`.
  have key : T.conjStarAlgEquiv ((U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) =
      (V : K →L[ℂ] K) * π J a * star (V : K →L[ℂ] K) := by
    rw [← hT _ (A.algebras.monotone hgL hga),
      ← h.compatible _ (mem_univ _) _ (mem_univ _) hgL _ hga,
      h.compatible _ (mem_univ _) _ (mem_univ _) hmap _ hga,
      hP.map_mul P rfl _ (mul_mem hUP haP) _ (star_mem hUP), hP.map_mul P rfl _ hUP _ haP,
      hP.map_star P rfl _ hUP, h.compatible J (mem_univ _) P (mem_univ _) hJP a ha]
  have hVV : star (V : K →L[ℂ] K) * (V : K →L[ℂ] K) = 1 := Unitary.coe_star_mul_self V
  calc π J a = star (V : K →L[ℂ] K) * ((V : K →L[ℂ] K) * π J a * star (V : K →L[ℂ] K)) * V := by
        simp only [mul_assoc, hVV, mul_one]
        rw [← mul_assoc, hVV, one_mul]
    _ = _ := by rw [← key]; rfl

/-- A unitary onto two copies collects all slots but one in the first copy. -/
private theorem exists_equiv_place_eq_map (S : H ≃ₗᵢ[ℂ] H ⊗̂ H) {m : ℕ} (i : Fin (m + 2)) :
    ∃ V : HilbertTensorPow H (m + 2) ≃ₗᵢ[ℂ] H ⊗̂ H,
      ∀ a z, V (place i a z) = HilbertTensor.map 1 a (V z) := by
  obtain ⟨e⟩ := exists_equiv_of_square S m
  let f : (Fin (m + 2) → H) → H ⊗̂ H :=
    fun x ↦ HilbertTensor.tmul (e (ptmul (x ∘ i.succAbove))) (x i)
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq ptmul f dense_span_ptmul
    (by intro x y; simp [f, inner_ptmul, Fin.prod_univ_succAbove _ i, mul_comm])
  have hsurj : Function.Surjective V := by
    let R : Submodule ℂ (H ⊗̂ H) := LinearMap.range V.toLinearMap
    have hR : IsClosed (R : Set (H ⊗̂ H)) := V.isometry.isClosedEmbedding.isClosed_range
    have hall (v : HilbertTensorPow H (m + 1)) (y : H) : HilbertTensor.tmul (e v) y ∈ R := by
      let B : HilbertTensorPow H (m + 1) →L[ℂ] H ⊗̂ H :=
        (HilbertTensor.tmul.flip y).comp (e : HilbertTensorPow H (m + 1) →L[ℂ] H)
      have hB : IsClosed ((R.comap B.toLinearMap : Submodule ℂ _) :
          Set (HilbertTensorPow H (m + 1))) := hR.preimage B.continuous
      refine closure_minimal (Submodule.span_le.mpr ?_) hB (dense_span_ptmul v)
      rintro _ ⟨w, rfl⟩
      refine ⟨ptmul (i.insertNth y w : Fin (m + 2) → H), (hV _).trans ?_⟩
      have hw : (i.insertNth y w : Fin (m + 2) → H) ∘ i.succAbove = w := by
        funext k; simp
      simp only [f, hw, Fin.insertNth_apply_same]
      rfl
    intro v
    refine closure_minimal (Submodule.span_le.mpr ?_) hR (HilbertTensor.dense_span_tmul v)
    rintro _ ⟨v, w, rfl⟩
    simpa using hall (e.symm v) w
  let V' := LinearIsometryEquiv.ofSurjective V hsurj
  have hV' (x : Fin (m + 2) → H) : V' (ptmul x) = f x := hV x
  refine ⟨V', fun a z ↦ ?_⟩
  refine DFunLike.congr_fun (f := (V' : _ →L[ℂ] H ⊗̂ H) ∘L place i a)
    (g := HilbertTensor.map 1 a ∘L (V' : _ →L[ℂ] H ⊗̂ H)) (ext_ptmul fun x ↦ ?_) z
  have hx : Function.update x i (a (x i)) ∘ i.succAbove = x ∘ i.succAbove := by
    funext k; simp
  change V' (place i a (ptmul x)) = HilbertTensor.map 1 a (V' (ptmul x))
  rw [place_ptmul, hV', hV']
  simp [f, hx]

/-- On the algebra of an arc that has an arc at a distance, the action in one of at least two slots
is a unitary conjugation: the spatial split absorbs the other slots. -/
private theorem CircleNet.HasSpatialSplit.exists_equiv_place (hS : A.HasSpatialSplit) {n : ℕ}
    (hn : 2 ≤ n) (i : Fin n) {I I' : ProperArc}
    (hd : Disjoint (closure (I : Set (OnePoint ℝ))) (closure (I' : Set (OnePoint ℝ)))) :
    ∃ T : H ≃ₗᵢ[ℂ] HilbertTensorPow H n, ∀ a ∈ A.algebras I, place i a = T.conjStarAlgEquiv a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨S, hS'⟩ := hS I' I hd.symm
  obtain ⟨V, hV⟩ := exists_equiv_place_eq_map S i
  refine ⟨S.trans V.symm, fun a ha ↦ ContinuousLinearMap.ext fun z ↦ V.injective ?_⟩
  have hSa : S.conjStarAlgEquiv a = HilbertTensor.map 1 a := by
    simpa using hS' 1 (one_mem _) a ha
  rw [hV, ← hSa]
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

namespace CircleNet.IsPasted

/-- A pasted representation of a spatially split net with local implementers is a unitary
conjugation on every arc. `module: pasted-criterion.arcs` -/
theorem exists_equiv (hS : A.HasSpatialSplit) {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x r : Fin n → ℝ}
    (hx : IsCircleCuts x r) {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (J : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] HilbertTensorPow H n, ∀ a ∈ A.algebras J, π J a = V.conjStarAlgEquiv a := by
  -- A short arc at the left end of the core of cell `0`, and an arc at a distance from it.
  obtain ⟨p, hp⟩ : ∃ p, p = x 0 + r 0 := ⟨_, rfl⟩
  obtain ⟨q, hpq, hq, hqp⟩ : ∃ q, p < q ∧ q ≤ nextCut x 0 - r (0 + 1) ∧ q ≤ p + 1 / 4 :=
    ⟨min _ (p + 1 / 4), lt_min (hp ▸ hx.gap 0) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨T, hT⟩ := hS.exists_equiv_place hn 0 (I := .ofTurnIoo p q hpq (by linarith))
    (I' := .ofTurnIoo (p + 1 / 2) (p + 3 / 4) (by linarith) (by linarith)) (by
      rw [ProperArc.closure_ofTurnIoo, ProperArc.closure_ofTurnIoo]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      have := circleTurnPoint_injOn_Ico p ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨hs.1, by linarith [hs.2]⟩ he
      linarith [hs.2, ht.1])
  refine h.family.exists_equiv_of_arc hU (L := .ofTurnIoo p q hpq (by linarith)) (T := T)
    (fun a ha ↦ ?_) J
  rw [h.core 0 _ (image_mono (Ioo_subset_Ioo hp.ge hq)) a ha, hT a ha]

/-- The criterion for sectors holds for the line restriction of a pasted representation of a
spatially split net with local implementers. `module: pasted-criterion.criterion` -/
theorem criterion (hS : A.HasSpatialSplit) {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x r : Fin n → ℝ}
    (hx : IsCircleCuts x r) {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π)
    {lam : (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hlam : ∀ I : ProperArc, I.IsBounded → EqOn lam (π I) (A.algebras I)) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] HilbertTensorPow H n, ∀ J : ProperArc, J.IsBounded →
      Disjoint (J : Set (OnePoint ℝ)) I → ∀ a ∈ A.algebras J,
        lam a = (V : H →L[ℂ] HilbertTensorPow H n) ∘L a ∘L
          (V.symm : HilbertTensorPow H n →L[ℂ] H) := by
  obtain ⟨V, hV⟩ := h.exists_equiv hS hU hn hx I.compl
  refine ⟨V, fun J hJ hd a ha ↦ ?_⟩
  have hle := ProperArc.le_compl_of_disjoint hd
  rw [hlam J hJ ha, h.family.compatible J (mem_univ _) _ (mem_univ _) hle a ha,
    hV a (A.algebras.monotone hle ha)]
  rfl

end CircleNet.IsPasted

end CftAnyons
