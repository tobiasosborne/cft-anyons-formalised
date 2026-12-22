/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.ForMathlib.ProdL2Operators
import CftAnyons.Results.Nets.ShortArcExtension.Covariance

/-! # Between the bounded arcs and all proper arcs

A locally normal family on the bounded arcs comes from one map. Conversely, an intertwiner on the
bounded arcs intertwines on every proper arc, if the net is strongly additive and inner
continuous: strong additivity cuts an arc at infinity, and inner continuity generates the algebra
of an arc that misses infinity by bounded arcs. -/

@[expose] public section

open Set OnePoint

namespace CftAnyons
namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- A locally normal family on the bounded arcs is given by one map, because two bounded arcs lie
in a common one. `module: short-arc-extension.line` -/
theorem IsLocallyNormalFamily.exists_line
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalFamily {I | I.IsBounded} π) :
    ∃ lam : (H →L[ℂ] H) → (K →L[ℂ] K), A.IsLocallyNormalRep {I | I.IsBounded} lam ∧
      ∀ I : ProperArc, I.IsBounded → EqOn lam (π I) (A.algebras I) := by
  classical
  let lam (a : H →L[ℂ] H) : K →L[ℂ] K :=
    if ha : ∃ I : ProperArc, I.IsBounded ∧ a ∈ A.algebras I then π ha.choose a else 0
  have key (I : ProperArc) (hI : I.IsBounded) : EqOn lam (π I) (A.algebras I) := fun a ha ↦ by
    have he : ∃ I : ProperArc, I.IsBounded ∧ a ∈ A.algebras I := ⟨I, hI, ha⟩
    obtain ⟨L, hL, h₁, h₂⟩ := ProperArc.exists_bounded_superarc he.choose_spec.1 hI
    simp only [lam, dite_eq_left he]
    rw [h.compatible _ he.choose_spec.1 L hL h₁ a he.choose_spec.2, h.compatible I hI L hL h₂ a ha]
  have rep (I : ProperArc) (hI : I.IsBounded) := (h.rep I hI).congr (key I hI)
  exact ⟨lam, ⟨(rep _ (ProperArc.isBounded_ofIoo 0 1 one_pos)).map_one,
    fun I hI ↦ (rep I hI).map_add I rfl, fun I hI ↦ (rep I hI).map_smul I rfl,
    fun I hI ↦ (rep I hI).map_mul I rfl, fun I hI ↦ (rep I hI).map_star I rfl,
    fun I hI ↦ (rep I hI).normal I rfl⟩, key⟩

/-- The direct sum of the identity and a locally normal representation on one arc. -/
private theorem exists_id_sum {I : ProperArc} {π : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep {I} π) :
    ∃ ρ : (H →L[ℂ] H) → (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)), A.IsLocallyNormalRep {I} ρ ∧
      ∀ a x y, ρ a (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (a x, π a y) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  let i₁ : H →L[ℂ] WithLp 2 (H × K) := e.symm.toContinuousLinearMap ∘L .inl ℂ H K
  let i₂ : K →L[ℂ] WithLp 2 (H × K) := e.symm.toContinuousLinearMap ∘L .inr ℂ H K
  let p₁ : WithLp 2 (H × K) →L[ℂ] H := .fst ℂ H K ∘L e.toContinuousLinearMap
  let p₂ : WithLp 2 (H × K) →L[ℂ] K := .snd ℂ H K ∘L e.toContinuousLinearMap
  let ρ (a : H →L[ℂ] H) := i₁ ∘L a ∘L p₁ + i₂ ∘L π a ∘L p₂
  have hρ (a x y) : ρ a (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (a x, π a y) := by
    change WithLp.toLp 2 (a x, (0 : K)) + WithLp.toLp 2 ((0 : H), π a y) = _
    rw [← WithLp.toLp_add]
    simp
  refine ⟨ρ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hρ⟩
  · refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
    simp [hρ, h.map_one]
  all_goals rintro _ rfl
  · intro a ha b hb
    refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
    simp [hρ, h.map_add _ rfl a ha b hb, ← WithLp.toLp_add]
  · intro z a ha
    refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
    simp [hρ, h.map_smul _ rfl z a ha, ← WithLp.toLp_smul]
  · intro a ha b hb
    refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
    simp [hρ, h.map_mul _ rfl a ha b hb]
  · intro a ha
    refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
    rw [hρ, h.map_star _ rfl a ha]
    exact (ContinuousLinearMap.adjoint_toLp_of_diag (hρ a) x y).symm
  · exact fun r ↦ (((IsNormalOn.id _).comp_clm i₁ p₁) r).add (((h.normal _ rfl).comp_clm i₂ p₂) r)

/-- An operator that intertwines the identity with a locally normal representation on a generating
set intertwines them on the whole algebra. -/
private theorem intertwiner_of_generating {I : ProperArc} {π : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep {I} π) {G : Set (H →L[ℂ] H)} (hG : G ⊆ A.algebras I)
    (hstar : ∀ a ∈ G, star a ∈ G)
    (hgen : (A.algebras I : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer G))
    {S : H →L[ℂ] K} (hS : ∀ a ∈ G, π a ∘L S = S ∘L a) :
    ∀ a ∈ A.algebras I, π a ∘L S = S ∘L a := by
  -- The corner of `S` commutes with the direct sum of the identity and `π`.
  obtain ⟨ρ, hρ, hρa⟩ := exists_id_sum h
  let T : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
      .inr ℂ H K ∘L S ∘L .fst ℂ H K ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap
  have hT (x y) : T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, S x) := rfl
  have hiff (a : H →L[ℂ] H) : Commute (ρ a) T ↔ π a ∘L S = S ∘L a := by
    constructor
    · intro hc
      ext x
      have := congrArg WithLp.snd (DFunLike.congr_fun hc.eq (WithLp.toLp 2 (x, 0)))
      simpa [hρa, hT] using this
    · intro hc
      refine ContinuousLinearMap.ext_toLp fun x y ↦ ?_
      have := DFunLike.congr_fun hc x
      simpa [hρa, hT] using this
  exact fun a ha ↦ (hiff a).1
    (hρ.commute_of_generating hG hstar hgen.symm (fun b hb ↦ (hiff b).2 (hS b hb)) a ha)

/-- Let the net be strongly additive and inner continuous. An operator that intertwines the vacuum
representation with a locally normal family on the bounded arcs does so on every proper arc.
`module: short-arc-extension.line_intertwiner` -/
theorem IsLocallyNormalFamily.intertwiner_of_line (hA : A.IsStronglyAdditive)
    (hc : A.IsInnerContinuous) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalFamily univ π) (S : H →L[ℂ] K)
    (hS : ∀ I : ProperArc, I.IsBounded → ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a) :
    ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a := by
  -- An arc that misses infinity: the arcs compactly inside it are bounded.
  have miss (I : ProperArc) (hI : (∞ : OnePoint ℝ) ∉ I) :
      ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a := by
    have hle {J : ProperArc} (hJ : J.CompactlyInside I) : J ≤ I := subset_closure.trans hJ
    let G : Set (H →L[ℂ] H) :=
      ⋃ (J : ProperArc) (_ : J.CompactlyInside I), (A.algebras J : Set (H →L[ℂ] H))
    have hG (a : H →L[ℂ] H) : a ∈ G ↔ ∃ J : ProperArc, J.CompactlyInside I ∧ a ∈ A.algebras J := by
      simp only [G, mem_iUnion, SetLike.mem_coe, exists_prop]
    refine intertwiner_of_generating (h.rep I (mem_univ _)) (G := G) (fun a ha ↦ ?_)
      (fun a ha ↦ ?_) (hc I) fun a ha ↦ ?_ <;> obtain ⟨J, hJ, ha⟩ := (hG a).1 ha
    · exact A.algebras.monotone (hle hJ) ha
    · exact (hG _).2 ⟨J, hJ, star_mem ha⟩
    · rw [← h.compatible J (mem_univ _) I (mem_univ _) (hle hJ) a ha]
      exact hS J (fun hm ↦ hI (hJ hm)) a ha
  intro I
  by_cases hI : (∞ : OnePoint ℝ) ∈ I
  · -- Cut the arc at infinity.
    obtain ⟨I₁, I₂, hcut, -⟩ := I.exists_cut hI
    have h₁ := subset_union_left.trans hcut.symm.subset
    have h₂ := subset_union_right.trans hcut.symm.subset
    have hle₁ : I₁ ≤ I := h₁.trans sdiff_subset
    have hle₂ : I₂ ≤ I := h₂.trans sdiff_subset
    refine intertwiner_of_generating (h.rep I (mem_univ _))
      (union_subset (A.algebras.monotone hle₁) (A.algebras.monotone hle₂))
      (fun a ha ↦ ha.imp star_mem star_mem) (hA I I₁ I₂ ∞ hI hcut) ?_
    rintro a (ha | ha)
    · rw [← h.compatible I₁ (mem_univ _) I (mem_univ _) hle₁ a ha]
      exact miss I₁ (fun hm ↦ (h₁ hm).2 rfl) a ha
    · rw [← h.compatible I₂ (mem_univ _) I (mem_univ _) hle₂ a ha]
      exact miss I₂ (fun hm ↦ (h₂ hm).2 rfl) a ha
  · exact miss I hI

end CircleNet
end CftAnyons
