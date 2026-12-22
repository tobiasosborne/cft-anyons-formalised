/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Fusion.ChargedGroupCode
import CftAnyons.Results.Fusion.MarkTransfer.Cut
import CftAnyons.Results.Fusion.RingLocality
import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The transfer at the cut between two site codes

A part of the module `mark-transfer`. The transfer of `MarkTransfer.Cut` for the first `r` of `n`
groups acts between the rings of sites at two punctures, of which the first is the unit up to
isomorphism. The words with the mark in the run change the puncture of the mark and get the phases
of the new code, the words with the mark outside go to zero. So between the two codes only the
weight `r / n` of the run remains.

## Main results

* `CategoryTheory.Center.exists_codeTransfer`: the transfer between the site codes.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap
open scoped InnerProductSpace DaggerCategory ComplexOrder

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Code

/-- An object isomorphic to the unit is unitarily isomorphic to it. -/
private theorem exists_isUnitary_of_iso_unit {b : C} (i : b ≅ 𝟙_ C) :
    ∃ w : 𝟙_ C ≅ b, w.IsUnitary := by
  set c := unitScalar (i.inv ≫ i.inv†) with hc
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 (unitScalar_comp_dagger_nonneg i.inv)
  have hcr : c = (c.re : ℂ) := Complex.ext rfl hi.symm
  have h : i.inv ≫ i.inv† = c • 𝟙 (𝟙_ C) := (unitScalar_smul_id _).symm
  have hc₀ : c.re ≠ 0 := fun h₀ ↦ by
    rw [hcr, h₀, Complex.ofReal_zero, zero_smul, DaggerCategory.comp_dagger_eq_zero_iff] at h
    refine id_ne_zero (𝟙_ C) ?_
    rw [← i.inv_hom_id, h, Limits.zero_comp]
  have hs : ((√c.re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne hr hc₀.symm)).ne'
  have h₁ : ((√c.re : ℝ) : ℂ) * ((√c.re : ℝ) : ℂ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr, ← hcr]
  have h₂ : i.inv† = c • i.hom := by
    rw [← cancel_epi i.inv, h, Linear.comp_smul, i.inv_hom_id]
  refine ⟨{ hom := ((√c.re : ℝ) : ℂ)⁻¹ • i.inv
            inv := ((√c.re : ℝ) : ℂ) • i.hom
            hom_inv_id := ?_
            inv_hom_id := ?_ }, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, i.inv_hom_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, i.hom_inv_id]
  · change (((√c.re : ℝ) : ℂ)⁻¹ • i.inv)† = ((√c.re : ℝ) : ℂ) • i.hom
    rw [DaggerLinear.dagger_smul, h₂, smul_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    refine congrArg (· • i.hom) ?_
    nth_rw 2 [← h₁]
    rw [inv_mul_cancel_left₀ hs]

/-- The norm `ν` of the identity of a puncture, and its unit vector `ν⁻¹ • 𝟙`. -/
private theorem exists_unitVector_eq {p : Puncture C} (hp : 𝟙 p.obj.obj.1 ≠ 0) :
    ∃ ν : ℝ, 0 < ν ∧ traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1) = (ν ^ 2 : ℝ) ∧
      p.unitVector = ((ν⁻¹ : ℝ) : ℂ) • 𝟙 p.obj.obj.1 := by
  let δ := traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 (traceForm_self_nonneg p.dual (𝟙 p.obj.obj.1))
  have hδ : δ = (δ.re : ℂ) := Complex.ext rfl hi.symm
  have hr' : δ.re ≠ 0 := fun h ↦ hp <| (traceForm_self_eq_zero_iff p.dual).1 <| by
    change δ = 0
    rw [hδ, h, Complex.ofReal_zero]
  have hs : δ = ((√δ.re ^ 2 : ℝ) : ℂ) := by rw [Real.sq_sqrt hr]; exact hδ
  exact ⟨√δ.re, Real.sqrt_pos.2 (lt_of_le_of_ne hr hr'.symm), hs, rfl⟩

/-- Orthonormal copies of the object of a puncture give an orthonormal family of states. -/
private theorem orthonormal_unitVector_comp {p : Puncture C} (hp : 𝟙 p.obj.obj.1 ≠ 0) {Y : C}
    {M : ℕ} {κ : Type*} {f : κ → (p.obj.obj.1 ⟶ tensorPow Y M)} (hf : IsObjectCopies f) :
    Orthonormal ℂ (E := RingSpace p.obj.obj p.dual Y M) fun k ↦ p.unitVector ≫ f k := by
  classical
  obtain ⟨ν, hν, h, hu⟩ := exists_unitVector_eq hp
  refine orthonormal_iff_ite.2 fun k l ↦ (ringSpace_inner p.dual _ _).trans ?_
  have e : (p.unitVector ≫ f l) ≫ (p.unitVector ≫ f k)† =
      if k = l then ((ν⁻¹ ^ 2 : ℝ) : ℂ) • 𝟙 _ else 0 := by
    simp only [hu, Linear.smul_comp, Category.id_comp, DaggerLinear.dagger_smul, Linear.comp_smul,
      Complex.star_def, Complex.conj_ofReal, smul_smul]
    split_ifs with hkl
    · rw [hkl, hf.1, ← Complex.ofReal_mul, sq]
    · rw [hf.2 l k (Ne.symm hkl), smul_zero]
  rw [traceForm, e]
  split_ifs
  · have h' : traceForm p.dual (𝟙 p.obj.obj.1) (((ν⁻¹ ^ 2 : ℝ) : ℂ) • 𝟙 p.obj.obj.1) = 1 := by
      have h₂ : traceForm p.dual (𝟙 p.obj.obj.1) (((ν⁻¹ ^ 2 : ℝ) : ℂ) • 𝟙 p.obj.obj.1) =
          ((ν⁻¹ ^ 2 : ℝ) : ℂ) * traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1) := by
        simp only [traceForm, trace, Linear.smul_comp, Linear.comp_smul,
          MonoidalLinear.whiskerLeft_smul, map_smul, smul_eq_mul]
      rw [h₂, h, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hν.ne', one_pow,
        Complex.ofReal_one]
    simpa [traceForm] using h'
  · simp [trace]

/-- Two codes of one word space, by sums of the vectors `e (w, k)` and `f (w, k)` over `k`, and an
operator that carries the terms with `k ∈ S` of the first to those of the second and kills the
others: what remains is the weight of `S`. -/
private theorem adjoint_comp_comp_eq_smul_one {ι β κ H K L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (b : HilbertBasis (ι → β) ℂ H) [Fintype κ] [DecidableEq κ] (S : Finset κ)
    {e : (ι → β) × κ → K} {f : (ι → β) × κ → L} (hf : Orthonormal ℂ f) {A : H →L[ℂ] K}
    {B : H →L[ℂ] L} {T : K →L[ℂ] L} {c : ℝ} {φ ψ : κ → ℂ} (hψ : ∀ k, ‖ψ k‖ = 1)
    (hA : ∀ w, A (b w) = (c : ℂ) • ∑ k, φ k • e (w, k))
    (hB : ∀ w, B (b w) = (c : ℂ) • ∑ k, ψ k • f (w, k))
    (hT : ∀ w k, T (φ k • e (w, k)) = if k ∈ S then ψ k • f (w, k) else 0) :
    adjoint B ∘L T ∘L A = ((c ^ 2 * S.card : ℝ) : ℂ) • 1 := by
  classical
  refine wordBasis_matrix_ext (b := b) b fun w' w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right, hA, hB,
    map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner, smul_apply,
    one_apply_eq_self, inner_smul_right,
    orthonormal_iff_ite.1 b.orthonormal]
  simp only [hT, inner_sum, inner_smul_left, apply_ite (inner ℂ _), inner_smul_right,
    inner_zero_right, orthonormal_iff_ite.1 hf, Prod.mk.injEq]
  by_cases h : w' = w
  · have hψ' (k) : ψ k * starRingEnd ℂ (ψ k) = 1 := by
      rw [Complex.mul_conj', hψ]; simp
    simp [h, hψ', sq, mul_assoc]
  · simp [h]

/-- The transfer at the cut, read on the rings of sites: it has norm at most one, it intertwines the
operators on the sites of the last `n - r` groups, and between the site codes it is the scalar
`r / n`. Auxiliary to `module: mark-transfer.exists`. -/
theorem exists_codeTransfer (Y Y' : C) [ExactPairing Y Y'] {ι : Type*}
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) {n R m d r l : ℕ} [NeZero n]
    (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (s : ι)
    (hrn : r < n) (h : l + R * m * r = n * (R * m)) :
    ∃ T : RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      ‖T‖ ≤ 1 ∧
      (∀ B : tensorPow Y l ⟶ tensorPow Y l,
        ringOp (ζ s).dual (arcOp (ζ s).obj.obj Y Y' h ((R * m * r : ℕ) : ℤ) B) ∘L T =
          T ∘L ringOp (ζ o).dual (arcOp (ζ o).obj.obj Y Y' h ((R * m * r : ℕ) : ℤ) B)) ∧
      adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L T ∘L chargedSiteCode ζ spin (R := R) e o =
        ((r / n : ℝ) : ℂ) • (1 : SpinWords n d →L[ℂ] SpinWords n d) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, r + k = n := ⟨n - r, by omega⟩
  obtain rfl : l = k * (R * m) := by
    subst hk
    linarith [add_mul r k (R * m), mul_comm r (R * m)]
  have h' : r * (R * m) + k * (R * m) = n * (R * m) := by rw [← add_mul, hk]
  let g := fun x ↦ chargedCopies (R := R) e x ≫ (blockPowerIso Y m R).hom
  have hg : IsObjectCopies g := isObjectCopies_chargedCopies hR he
  let v (x : Fin d) : 𝟙_ C ⟶ tensorPow Y (R * m) := g (x, none)
  let c (t : ι) (p : Fin d × Fin R) : (ζ t).obj.obj.1 ⟶ tensorPow Y (R * m) :=
    g (p.1, some (t, p.2))
  have hv : IsUnitCopies v :=
    ⟨fun x ↦ hg.1 (x, none), fun x x' h ↦ hg.2 _ _ fun h' ↦ h (Prod.ext_iff.1 h').1⟩
  have hc (t) : IsObjectCopies (c t) := by
    refine ⟨fun p ↦ hg.1 (p.1, some (t, p.2)), fun p q hpq ↦ hg.2 _ _ fun h' ↦ hpq ?_⟩
    simpa [Prod.ext_iff] using h'
  have hvc (t x p) : v x ≫ (c t p)† = 0 := hg.2 (x, none) (p.1, some (t, p.2)) (by simp)
  -- the words with the mark `t` on `N` groups, read on sites
  let W (t : ι) (N : ℕ) (p : (Fin N → Fin d) × Fin N × Fin R) :
      (ζ t).obj.obj.1 ⟶ tensorPow Y (N * (R * m)) :=
    markWord (c t (p.1 p.2.1, p.2.2)) v N p.2.1 p.1 ≫ (blockPowerIso Y (R * m) N).hom
  have hW (t N) : IsObjectCopies (W t N) :=
    isObjectCopies_comp_iso (blockPowerIso_isUnitary Y (R * m) N)
      (isObjectCopies_markWord hv (hc t) (hvc t) N)
  -- the phases
  let φ (t : ι) (a i : ℕ) : ℂ := markPhase (spin t) (n * R) ^ (a * R + i)
  have hφ (t a i) : ‖φ t a i‖ = 1 := by
    have : ‖markPhase (spin t) (n * R)‖ = 1 := by
      rw [markPhase, ← Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (spin t / (n * R : ℕ))))]
      push_cast
      rfl
    simp only [φ, norm_pow, this, one_pow]
  have hφ' (t a i) : starRingEnd ℂ (φ t a i) * φ t a i = 1 := by
    rw [Complex.conj_mul', hφ]; simp
  -- the transfer
  obtain ⟨w, hw⟩ : ∃ w : 𝟙_ C ≅ (ζ o).obj.obj.1, w.IsUnitary :=
    exists_isUnitary_of_iso_unit ho.some
  obtain ⟨μ, hμ, hμ', hμu⟩ := exists_unitVector_eq (hζ.ne_zero o)
  obtain ⟨ν, hν, hν', hνu⟩ := exists_unitVector_eq (hζ.ne_zero s)
  obtain ⟨T, hT, hTW, hTm, hTv⟩ := exists_cutTransfer (ζ s).dual (ζ o).dual w hw (tensorPowIso Y h')
    (tensorPowIso_isUnitary Y h') (hW o r) (hW s r)
    (c := fun p ↦ φ s p.2.1 p.2.2 * starRingEnd ℂ (φ o p.2.1 p.2.2)) (fun p ↦ by
      simp only [Complex.star_def, map_mul, Complex.conj_conj]
      linear_combination (φ o p.2.1 p.2.2 * starRingEnd ℂ (φ o p.2.1 p.2.2)) * hφ' s p.2.1 p.2.2 +
        hφ' o p.2.1 p.2.2) hμ hν hμ' hν'
  refine ⟨LinearMap.toContinuousLinearMap (E := RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)))
    (F' := RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m))) T, ?_, fun B ↦ ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact Real.sqrt_le_sqrt (Complex.le_def.1 (hT f)).1
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    let B' : tensorPow Y (k * (R * m)) ⟶ tensorPow Y (k * (R * m)) :=
      (tensorPowIso Y (n := 0) rfl).inv ≫ B ▷ tensorPow Y 0 ≫ (tensorPowIso Y (n := 0) rfl).hom
    have hB (t) : arcOp (ζ t).obj.obj Y Y' h ((R * m * r : ℕ) : ℤ) B = Linear.rightComp ℂ _
        ((tensorPowIso Y h').inv ≫ tensorPow Y (r * (R * m)) ◁ B' ≫ (tensorPowIso Y h').hom) := by
      refine Eq.trans ?_ (arcOp_natCast (ζ t).obj.obj Y Y' (p := 0) h h' B)
      exact congrArg (fun j : ℕ ↦ arcOp (ζ t).obj.obj Y Y' h (j : ℤ) B) (mul_comm (R * m) r)
    change arcOp (ζ s).obj.obj Y Y' h _ B (T f) = T (arcOp (ζ o).obj.obj Y Y' h _ B f)
    rw [hB, hB]
    exact (hTW _ f).symm
  · let φ' (t : ι) (p : Fin n × Fin R) : ℂ := φ t p.1 p.2
    let E (t : ι) (p : (ZMod n → Fin d) × Fin n × Fin R) :
        RingSpace (ζ t).obj.obj (ζ t).dual Y (n * (R * m)) :=
      (ζ t).unitVector ≫ W t n (p.1 ∘ ZMod.finEquiv n, p.2)
    have hE (t) : Orthonormal ℂ (E t) := by
      refine (orthonormal_unitVector_comp (hζ.ne_zero t) (hW t n)).comp
        (fun p : (ZMod n → Fin d) × Fin n × Fin R ↦ (p.1 ∘ ZMod.finEquiv n, p.2))
        fun p q hpq ↦ Prod.ext ?_ (Prod.ext_iff.1 hpq).2
      exact (ZMod.finEquiv n).surjective.injective_comp_right (Prod.ext_iff.1 hpq).1
    have hcode (t w) : chargedSiteCode ζ spin (R := R) e t (spinWordBasis n d w) =
        (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ p, φ' t p • E t (w, p) := by
      rw [Fintype.sum_prod_type]
      exact chargedCode_apply _ _ g t _ _ w
    let S : Finset (Fin n × Fin R) := {p | p.1.val < r}
    refine (adjoint_comp_comp_eq_smul_one (spinWordBasis n d) S (hE s) (fun p ↦ hφ s p.1 p.2)
      (hcode o) (hcode s) fun w p ↦ ?_).trans ?_
    · obtain ⟨a, i⟩ := p
      have hμ₀ : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
      have hν₀ : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
      obtain ⟨a, rfl⟩ : ∃ a', a = Fin.cast hk a' := ⟨Fin.cast hk.symm a, rfl⟩
      have hT' : T (φ' o (Fin.cast hk a, i) • E o (w, Fin.cast hk a, i)) =
          φ' o (Fin.cast hk a, i) • ((μ⁻¹ : ℝ) : ℂ) • T (W o n (w ∘ ZMod.finEquiv n,
            Fin.cast hk a, i)) := by
        simp only [E, hμu, Linear.smul_comp, Category.id_comp]
        exact (T.map_smul _ _).trans (congrArg _ (T.map_smul _ _))
      refine hT'.trans ?_
      refine Fin.addCases (fun x ↦ ?_) (fun x ↦ ?_) a
      · have hS : (Fin.cast hk (Fin.castAdd k x), i) ∈ S := by simp [S]
        rw [ite_eq_left hS]
        have e (t) := markWord_cut_mark hk h' (c t ((w ∘ ZMod.finEquiv n)
          (Fin.cast hk (Fin.castAdd k x)), i)) v (w ∘ ZMod.finEquiv n) x
        have e₁ := (congrArg T (e o)).trans ((hTm (fun i ↦ (w ∘ ZMod.finEquiv n)
          (Fin.cast hk (Fin.castAdd k i)), x, i) _).trans (congrArg (fun f ↦ ((μ / ν : ℝ) : ℂ) •
            (φ s x i * starRingEnd ℂ (φ o x i)) • f) (e s).symm))
        have e₂ (f : (ζ s).obj.obj.1 ⟶ tensorPow Y (n * (R * m))) :
            φ o x i • ((μ⁻¹ : ℝ) : ℂ) • ((μ / ν : ℝ) : ℂ) •
              (φ s x i * starRingEnd ℂ (φ o x i)) • f = φ s x i • (((ν⁻¹ : ℝ) : ℂ) • 𝟙 _) ≫ f := by
          rw [Linear.smul_comp, Category.id_comp]
          simp only [smul_smul]
          congr 1
          push_cast
          field_simp
          linear_combination φ s x i * hφ' o x i
        refine (congrArg (fun f ↦ φ o x i • ((μ⁻¹ : ℝ) : ℂ) • f) e₁).trans ((e₂ _).trans ?_)
        rw [← hνu]
        rfl
      · have hS : (Fin.cast hk (Fin.natAdd r x), i) ∉ S := by simp [S]
        rw [ite_eq_right hS]
        have e := markWord_cut_unit hk h' (c o ((w ∘ ZMod.finEquiv n)
          (Fin.cast hk (Fin.natAdd r x)), i)) v (w ∘ ZMod.finEquiv n) x
        have e₁ := (congrArg T e).trans (hTv _ (fun p ↦ (comp_iso_dagger
          (blockPowerIso_isUnitary Y (R * m) r) _ _).trans
            (unitWord_comp_markWord_dagger (fun y ↦ hvc o y _) _ _ _)) _)
        refine (congrArg (fun f ↦ φ' o (Fin.cast hk (Fin.natAdd r x), i) •
          ((μ⁻¹ : ℝ) : ℂ) • f) e₁).trans ?_
        rw [smul_zero, smul_zero]
        rfl
    · have hS : S.card = r * R := by
        have : S = (Finset.univ.filter fun a : Fin n ↦ a.val < r) ×ˢ Finset.univ := by
          ext p; simp [S]
        rw [this, Finset.card_product, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
          min_eq_right hrn.le]
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      have hR' : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
      rw [hS, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      congr 2
      push_cast
      field_simp

end Code

end CategoryTheory.Center
