/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LinkInteraction
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import CftAnyons.Results.Limits.LinkInteraction.Residue
import CftAnyons.Results.Limits.LinkInteraction.Weyl
import CftAnyons.Results.Limits.LinkInteraction.Words

/-!
# The perturbation coefficients of the interaction of spins and links

A word of moves returns to the empty links only if the total label moved at every vertex is the
same. If a vertex is omitted the total is zero, and the word acts on the spins by a scalar. The
words that use every vertex once carry one common label, and their sum is the supplied operator.
-/

@[expose] public section

open ContinuousLinearMap Metric
open scoped InnerProductSpace

namespace CftAnyons

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {d : ℕ}
  {s t : E → V}

/-! ### Moves -/

/-- The words of spins with the registers in the state `ω`. -/
private def linkPlace (ω : E → LinkLabel V d) :
    EuclideanSpace ℂ (V → Fin d) →L[ℂ] LinkSpace V E d :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (V → Fin d) ℂ).toBasis.constr ℂ
    fun x ↦ EuclideanSpace.single (x, ω) 1)

private theorem linkPlace_single (ω : E → LinkLabel V d) (x : V → Fin d) :
    linkPlace ω (EuclideanSpace.single x 1) = EuclideanSpace.single (x, ω) 1 := by
  have h := (EuclideanSpace.basisFun (V → Fin d) ℂ).toBasis.constr_basis ℂ
    (fun x ↦ EuclideanSpace.single (x, ω) (1 : ℂ)) x
  rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h

private theorem adjoint_linkPlace_comp [NeZero d] (ω : E → LinkLabel V d) :
    adjoint (linkPlace (0 : E → LinkLabel V d)) ∘L linkPlace ω = if ω = 0 then 1 else 0 := by
  refine clm_ext_single fun x ↦ ?_
  ext y
  rw [comp_apply, adjoint_apply_coord, linkPlace_single, linkPlace_single,
    EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  split_ifs with h h' h'
  · change _ = (EuclideanSpace.single x (1 : ℂ)) y
    rw [PiLp.single_apply, ite_eq_left (Prod.ext_iff.1 h).1]
  · exact absurd (Prod.ext_iff.1 h).2.symm h'
  · change _ = (EuclideanSpace.single x (1 : ℂ)) y
    rw [PiLp.single_apply, ite_eq_right fun h1 ↦ h (Prod.ext h1 h'.symm)]
  · rfl

/-- The change of the registers when the label `q` is moved at the vertex `v`. -/
private def linkStep [NeZero d] (s t : E → V) (v : V) (q : LinkLabel V d) : E → LinkLabel V d :=
  fun e ↦ (if s e = v then q else 0) - if t e = v then q else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem linkStep_neg [NeZero d] (v : V) (q : LinkLabel V d) :
    linkStep s t v (-q) = -linkStep s t v q := by
  funext e
  simp only [linkStep, Pi.neg_apply, neg_sub]
  split_ifs <;> simp

variable [NeZero d]

private theorem linkMove_eq (v : V) (h : V → Fin d × Fin d) :
    linkMove s t v h = monomialOp (fun x : (V → Fin d) × (E → LinkLabel V d) ↦
      (fun u ↦ x.1 u + ((Pi.single v (h v) : V → Fin d × Fin d) u).1, x.2 + linkStep s t v (h, 1)))
      fun x ↦ weylPhase (h v) (x.1 v) := by
  rw [linkMove]
  congr 1
  funext x
  refine Prod.ext (funext fun u ↦ ?_) (funext fun e ↦ ?_)
  · by_cases hu : u = v
    · subst hu; simp
    · simp [hu]
  · simp only [linkStep, Pi.add_apply]
    split_ifs <;> simp [add_sub_assoc, sub_eq_add_neg]

private theorem linkMove_comp_linkPlace (v : V) (h : V → Fin d × Fin d) (ω : E → LinkLabel V d) :
    linkMove s t v h ∘L linkPlace ω =
      linkPlace (ω + linkStep s t v (h, 1)) ∘L weylWord (Pi.single v (h v)) := by
  refine clm_ext_single fun x ↦ ?_
  rw [comp_apply, comp_apply, linkPlace_single, linkMove_eq, monomialOp_single, weylWord_single,
    map_smul, linkPlace_single, Finset.prod_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

private theorem adjoint_linkMove_mul_self (v : V) (h : V → Fin d × Fin d) :
    adjoint (linkMove (E := E) s t v h) * linkMove s t v h = 1 := by
  rw [linkMove_eq]
  refine adjoint_monomialOp_mul_self (fun x y hxy ↦ ?_) fun x ↦ norm_weylPhase _ _
  rw [Prod.mk.injEq] at hxy
  exact Prod.ext (funext fun u ↦ add_right_cancel (congrFun hxy.1 u)) (add_right_cancel hxy.2)

private theorem adjoint_linkMove_comp_linkPlace (v : V) (h : V → Fin d × Fin d)
    (ω : E → LinkLabel V d) :
    adjoint (linkMove s t v h) ∘L linkPlace ω =
      linkPlace (ω - linkStep s t v (h, 1)) ∘L adjoint (weylWord (Pi.single v (h v))) := by
  have h1 := linkMove_comp_linkPlace (s := s) (t := t) v h (ω - linkStep s t v (h, 1))
  rw [sub_add_cancel] at h1
  calc _ = adjoint (linkMove s t v h) ∘L (linkPlace ω ∘L weylWord (Pi.single v (h v))) ∘L
        adjoint (weylWord (Pi.single v (h v))) := by
        rw [comp_assoc, ← mul_def (weylWord _), weylWord_mul_adjoint_self]; rfl
    _ = (adjoint (linkMove s t v h) * linkMove s t v h) ∘L linkPlace (ω - linkStep s t v (h, 1)) ∘L
        adjoint (weylWord (Pi.single v (h v))) := by rw [← h1]; rfl
    _ = _ := by rw [adjoint_linkMove_mul_self]; rfl

/-- The term of the interaction that moves the label `p.2` at the vertex `p.1`. -/
private def linkTerm (s t : E → V) (a : (V → Fin d × Fin d) → ℂ) (p : V × LinkLabel V d) :
    LinkSpace V E d →L[ℂ] LinkSpace V E d :=
  if p.2.2 = 1 then a p.2.1 • linkMove s t p.1 p.2.1 else if p.2.2 = -1 then
    (starRingEnd ℂ (a (-p.2.1))) • adjoint (linkMove s t p.1 (-p.2.1)) else 0

/-- The action of `linkTerm` on the spins. -/
private def spinTerm (a : (V → Fin d × Fin d) → ℂ) (p : V × LinkLabel V d) :
    EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d) :=
  if p.2.2 = 1 then a p.2.1 • weylWord (Pi.single p.1 (p.2.1 p.1)) else if p.2.2 = -1 then
    (starRingEnd ℂ (a (-p.2.1))) • adjoint (weylWord (Pi.single p.1 ((-p.2.1) p.1))) else 0

private theorem linkTerm_comp_linkPlace (a : (V → Fin d × Fin d) → ℂ) (p : V × LinkLabel V d)
    (ω : E → LinkLabel V d) : linkTerm s t a p ∘L linkPlace ω =
      linkPlace (ω + linkStep s t p.1 p.2) ∘L spinTerm a p := by
  obtain ⟨v, h, ε⟩ := p
  simp only [linkTerm, spinTerm]
  split_ifs with h1 h2
  · subst h1
    rw [smul_comp, linkMove_comp_linkPlace, comp_smul]
  · subst h2
    rw [smul_comp, adjoint_linkMove_comp_linkPlace, comp_smul, sub_eq_add_neg, ← linkStep_neg,
      Prod.neg_mk, neg_neg]
  · simp

private theorem sum_zmod_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ ε, f ε = f 0 + (f 1 + f (-1)) := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, -1} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sum_linkTerm (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) :
    ∑ p, linkTerm s t (fun h ↦ linkRoot (Fintype.card V) (cutCoefficient s t) (weylCoeff K h)) p =
      linkInteraction s t K := by
  rw [Fintype.sum_prod_type, linkInteraction]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (-1 : ZMod 3) ≠ 1 := by decide
  have h3 : (0 : ZMod 3) ≠ -1 := by decide
  rw [Fintype.sum_prod_type_right, sum_zmod_three]
  simp only [linkTerm, h1.symm, h2, h3, ite_false, ite_true, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.neg _) fun h ↦ (starRingEnd ℂ (linkRoot (Fintype.card V)
    (cutCoefficient s t) (weylCoeff K h))) • adjoint (linkMove s t v h)

/-! ### Resolvents and words of moves -/

/-- The number of occupied registers. -/
private def linkCount (ω : E → LinkLabel V d) : ℕ := (Finset.univ.filter fun e ↦ ω e ≠ 0).card

private theorem inverse_comp_linkPlace {w : ℂ} (hw : ∀ k : ℕ, w - k ≠ 0) (ω : E → LinkLabel V d) :
    Ring.inverse (w • 1 - linkCost V E d) ∘L linkPlace ω =
      (w - linkCount ω)⁻¹ • linkPlace ω := by
  have h1 : w • 1 - linkCost V E d =
      monomialOp id fun x : (V → Fin d) × (E → LinkLabel V d) ↦ w - linkCount x.2 := by
    refine clm_ext_single fun x ↦ ?_
    rw [sub_apply, linkCost, monomialOp_single, monomialOp_single, sub_smul]
    rfl
  have h2 : (w • 1 - linkCost V E d) * monomialOp id
      (fun x : (V → Fin d) × (E → LinkLabel V d) ↦ (w - linkCount x.2)⁻¹) = 1 := by
    refine clm_ext_single fun x ↦ ?_
    rw [h1, mul_apply_eq_comp, monomialOp_single, map_smul, monomialOp_single, smul_smul]
    simp only [id_eq]
    rw [inv_mul_cancel₀ (hw _), one_smul]
    rfl
  have h3 : monomialOp id (fun x : (V → Fin d) × (E → LinkLabel V d) ↦ (w - linkCount x.2)⁻¹) *
      (w • 1 - linkCost V E d) = 1 := by
    refine clm_ext_single fun x ↦ ?_
    rw [h1, mul_apply_eq_comp, monomialOp_single, map_smul, monomialOp_single, smul_smul]
    simp only [id_eq]
    rw [mul_inv_cancel₀ (hw _), one_smul]
    rfl
  rw [show Ring.inverse (w • 1 - linkCost V E d) = monomialOp id _ from
    Ring.inverse_unit ⟨_, _, h2, h3⟩]
  refine clm_ext_single fun x ↦ ?_
  rw [comp_apply, smul_apply, linkPlace_single, monomialOp_single]
  rfl

/-- The register after the first `l` moves of a word. -/
private def linkPath (s t : E → V) {i : ℕ} (p : Fin i → V × LinkLabel V d) (l : ℕ) :
    E → LinkLabel V d :=
  ∑ m : Fin i, if m.val < l then linkStep s t (p m).1 (p m).2 else 0

/-- The contribution of a word of moves to the action on the spins. -/
private def wordTerm (s t : E → V) (a : (V → Fin d × Fin d) → ℂ) {i : ℕ}
    (p : Fin i → V × LinkLabel V d) :
    EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d) :=
  if ∑ m, linkStep s t (p m).1 (p m).2 = 0 then (List.ofFn fun m ↦ spinTerm a (p m)).reverse.prod
  else 0

private theorem compression_eq_sum (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ]
    EuclideanSpace ℂ (V → Fin d)) (i : ℕ) {w : ℂ} (hw : ∀ k : ℕ, w - k ≠ 0) :
    adjoint (linkInsert V E d) ∘L (Ring.inverse (w • 1 - linkCost V E d) *
      (linkInteraction s t K * Ring.inverse (w • 1 - linkCost V E d)) ^ i) ∘L linkInsert V E d =
    ∑ p : Fin i → V × LinkLabel V d, (∏ l : Fin (i + 1), (w - linkCount (linkPath s t p l))⁻¹) •
      wordTerm s t (fun h ↦ linkRoot (Fintype.card V) (cutCoefficient s t) (weylCoeff K h)) p := by
  have h := comp_eq_sum_words (I := linkPlace) (g := fun p : V × LinkLabel V d ↦
      linkStep s t p.1 p.2) (linkTerm_comp_linkPlace (s := s) (t := t)
    fun h ↦ linkRoot (Fintype.card V) (cutCoefficient s t) (weylCoeff K h))
    (inverse_comp_linkPlace hw) i
  rw [sum_linkTerm] at h
  change adjoint (linkPlace 0) ∘L (_ ∘L linkPlace 0) = _
  rw [h, comp_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [comp_smul, ← comp_assoc, adjoint_linkPlace_comp, wordTerm]
  congr 1
  split_ifs with h1
  · rfl
  · simp

/-! ### The labels of a returning word -/

/-- The register at the edge `e` after all moves is the difference of the totals at its ends. -/
private theorem sum_linkStep_apply {i : ℕ} (p : Fin i → V × LinkLabel V d) (e : E) :
    (∑ m, linkStep s t (p m).1 (p m).2) e =
      (∑ m, if (p m).1 = s e then (p m).2 else 0) - ∑ m, if (p m).1 = t e then (p m).2 else 0 := by
  rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
  simp only [linkStep, eq_comm]

private theorem total_eq (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cutSize s t S)
    {i : ℕ} {p : Fin i → V × LinkLabel V d} (hp : ∑ m, linkStep s t (p m).1 (p m).2 = 0)
    (x y : V) :
    (∑ m, if (p m).1 = x then (p m).2 else 0) = ∑ m, if (p m).1 = y then (p m).2 else 0 := by
  refine eq_of_cutSize_pos hcut (θ := fun x ↦ ∑ m, if (p m).1 = x then (p m).2 else 0)
    (fun e ↦ ?_) x y
  rw [← sub_eq_zero, ← sum_linkStep_apply, hp, Pi.zero_apply]

private theorem spinTerm_eq_smul (a : (V → Fin d × Fin d) → ℂ) (p : V × LinkLabel V d) :
    ∃ z : ℂ, spinTerm a p = z • weylWord (Pi.single p.1 (p.2.1 p.1)) := by
  rw [spinTerm]
  split_ifs
  · exact ⟨_, rfl⟩
  · obtain ⟨z, hz⟩ := adjoint_weylWord (Pi.single p.1 ((-p.2.1) p.1))
    refine ⟨starRingEnd ℂ (a (-p.2.1)) * z, ?_⟩
    rw [hz, smul_smul, ← Pi.single_neg, Pi.neg_apply, neg_neg]
  · exact ⟨0, by simp⟩

private theorem prod_spinTerm (a : (V → Fin d × Fin d) → ℂ) (L : List (V × LinkLabel V d)) :
    ∃ z : ℂ, (L.map (spinTerm a)).reverse.prod =
      z • weylWord (L.map fun p ↦ Pi.single p.1 (p.2.1 p.1)).sum := by
  induction L with
  | nil => exact ⟨1, by simp [weylWord_zero]⟩
  | cons p L ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := spinTerm_eq_smul a p
    refine ⟨z * z' * _, ?_⟩
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, hz, hz',
      smul_mul_smul_comm, weylWord_mul, smul_smul, List.map_cons, List.sum_cons, add_comm]

/-- A word of moves that omits a vertex acts on the spins by a scalar. -/
private theorem wordTerm_mem_span
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cutSize s t S)
    (a : (V → Fin d × Fin d) → ℂ) {i : ℕ} {p : Fin i → V × LinkLabel V d}
    (hp : ¬ Function.Surjective fun m ↦ (p m).1) :
    wordTerm s t a p ∈ Submodule.span ℂ {(1 : EuclideanSpace ℂ (V → Fin d) →L[ℂ] _)} := by
  rw [wordTerm]
  split_ifs with h0
  swap
  · exact zero_mem _
  obtain ⟨y, hy⟩ := not_forall.1 hp
  have h1 (x : V) : (∑ m, if (p m).1 = x then (p m).2 else 0) = 0 := by
    rw [total_eq hcut h0 x y]
    exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦ hy ⟨m, h⟩
  obtain ⟨z, hz⟩ := prod_spinTerm a (List.ofFn p)
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn] at hz
  have h2 : ∑ m, ((fun p : V × LinkLabel V d ↦ (Pi.single p.1 (p.2.1 p.1) :
      V → Fin d × Fin d)) ∘ p) m = 0 := by
    funext x
    have h3 := congrArg (fun q : LinkLabel V d ↦ q.1 x) (h1 x)
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at h3 ⊢
    rw [← h3]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases h : (p m).1 = x
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h2, weylWord_zero] at hz
  exact Submodule.mem_span_singleton.2 ⟨z, hz.symm⟩

end

end CftAnyons
