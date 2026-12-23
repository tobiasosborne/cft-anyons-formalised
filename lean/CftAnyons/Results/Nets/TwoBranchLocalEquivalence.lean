/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.PeriodicMajoranaRing
public import CftAnyons.Defs.TwoBranchSpace
import CftAnyons.Defs.CellArc
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.AntilinearPartSum
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.RamondLocalEquivalence
import CftAnyons.Results.Nets.SplitRotation
import CftAnyons.Results.Nets.TwoBranchPeriodicCut
import CftAnyons.Results.Nets.TwoBranchSpace

/-!
# The periodic fields of two branches are locally equivalent to the antiperiodic ones

Let `I` be an arc and let `a` be a turn whose point is not in `I`. The cut of two branches at `a` is
a real-linear isometry of the one-particle space onto itself, but its antilinear part is not
Hilbert–Schmidt. On the vectors localised in `I` it agrees with an isometry for which this is so.

## Main results

* `CftAnyons.IsFockRep.exists_twoBranch_periodic_localisation`: there is a unitary of the even part
  of a Fock representation that carries the products of two periodic fields localised in `I` to the
  products of the antiperiodic ones.

## Implementation notes

The extension of the cut in each branch and the rearrangement of the two coordinates of energy zero
give an isometry onto the sum of the one-particle space and `ℂ`. The summand `ℂ` is absorbed by
almost complex pairs that are localised in a larger arc and orthogonal to the vectors of `I`.
-/

@[expose] public section

open Set
open scoped ClosedSubmodule

namespace CftAnyons

/-! ### Hilbert–Schmidt antilinear parts -/

section Antilinear

variable {ι κ E E₂ G G₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂]

/-- The antilinear part of `R` is square summable over the basis `e`. -/
private abbrev HasSummableAntilinear (e : HilbertBasis ι ℂ E) (R : E ≃ₗᵢ[ℝ] E₂) : Prop :=
  Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2

/-- A complex-linear isometry, as a real-linear one, has no antilinear part. -/
private theorem exists_real_of_complex (R : E ≃ₗᵢ[ℂ] E₂) :
    ∃ R' : E ≃ₗᵢ[ℝ] E₂, (∀ x, R' x = R x) ∧
      ∀ e : HilbertBasis ι ℂ E, HasSummableAntilinear e R' := by
  refine ⟨{ R.toLinearEquiv.restrictScalars ℝ with norm_map' := R.norm_map }, fun _ ↦ rfl,
    fun e ↦ summable_zero.congr fun i ↦ ?_⟩
  change 0 = ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2
  rw [R.map_smul, smul_smul, Complex.I_mul_I]
  simp

/-- The direct sum of two isometries with Hilbert–Schmidt antilinear parts. -/
private theorem HasSummableAntilinear.prodCongr {e : HilbertBasis ι ℂ E} {e' : HilbertBasis κ ℂ G}
    {d : HilbertBasis (ι ⊕ κ) ℂ (WithLp 2 (E × G))} (hd : ∀ i, d (.inl i) = .toLp 2 (e i, 0))
    (hd' : ∀ k, d (.inr k) = .toLp 2 (0, e' k)) {R : E ≃ₗᵢ[ℝ] E₂} {R' : G ≃ₗᵢ[ℝ] G₂}
    (hR : HasSummableAntilinear e R) (hR' : HasSummableAntilinear e' R') :
    HasSummableAntilinear d (LinearIsometryEquiv.withLpProdCongr 2 R R') := by
  refine Summable.sum _ (hR.congr fun i ↦ ?_) (hR'.congr fun k ↦ ?_)
  · rw [Function.comp_apply, hd, ← WithLp.norm_toLp_fst 2 E₂ G₂]
    refine congrArg (‖WithLp.toLp 2 ·‖ ^ 2) (Prod.ext rfl ?_)
    change 0 = R' 0 + Complex.I • R' (Complex.I • 0)
    simp
  · rw [Function.comp_apply, hd', ← WithLp.norm_toLp_snd 2 E₂ G₂]
    refine congrArg (‖WithLp.toLp 2 ·‖ ^ 2) (Prod.ext ?_ rfl)
    change 0 = R 0 + Complex.I • R (Complex.I • 0)
    simp

/-- An isometry of `E` onto `E ⊕ E` with a Hilbert–Schmidt antilinear part absorbs a summand `ℂ`: it
makes room for one more dimension in the second copy. -/
private theorem exists_absorption_complex [CompleteSpace E] (e : HilbertBasis ℕ ℂ E)
    (T : E ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (hT : HasSummableAntilinear e T) :
    ∃ (d : HilbertBasis (ℕ ⊕ Unit) ℂ (WithLp 2 (E × ℂ))) (Λ : WithLp 2 (E × ℂ) ≃ₗᵢ[ℝ] E),
      HasSummableAntilinear d Λ ∧
        ∀ x, T x = .toLp 2 (x, 0) → Λ (.toLp 2 (x, 0)) = x := by
  obtain ⟨f, -⟩ : ∃ f : HilbertBasis Unit ℂ ℂ, ⇑f = fun _ ↦ 1 :=
    Orthonormal.exists_hilbertBasis (by simp) fun x hx ↦ by simpa using hx ()
  obtain ⟨θ, -⟩ := e.orthonormal.exists_isometryEquiv_prod f Equiv.natSumPUnitEquivNat.symm
  obtain ⟨d, hd, hd'⟩ := e.exists_prod f
  obtain ⟨b, -⟩ := e.exists_prod e
  obtain ⟨b', -⟩ := b.exists_prod f
  obtain ⟨L, -, hL⟩ := exists_real_of_complex (ι := Unit) (LinearIsometryEquiv.refl ℂ ℂ)
  obtain ⟨N, hN, hNs⟩ := exists_real_of_complex (ι := (ℕ ⊕ ℕ) ⊕ Unit)
    ((LinearIsometryEquiv.withLpProdAssoc 2 ℂ E E ℂ).trans
      (.withLpProdCongr 2 (.refl ℂ E) θ.symm))
  let T₁ : WithLp 2 (E × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (E × E) × ℂ) := .withLpProdCongr 2 T L
  have hT₁ : HasSummableAntilinear d T₁ := .prodCongr hd hd' hT (hL f)
  refine ⟨d, (T₁.trans N).trans T.symm, summable_antilinear_trans d b _ _
    (summable_antilinear_trans d b' _ _ hT₁ (hNs b')) (summable_antilinear_symm e b T hT),
    fun x hx ↦ ?_⟩
  change T.symm (N (.toLp 2 (T x, L 0))) = x
  rw [hN, LinearIsometryEquiv.symm_apply_eq, hx, L.map_zero]
  exact congrArg (WithLp.toLp 2) (Prod.ext rfl (map_zero θ.symm))

end Antilinear

/-! ### The two branches -/

/-- If `S` has a Hilbert–Schmidt antilinear part, then `x ↦ star (S (star x))` has one as well. -/
private theorem exists_conj {S : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hS : HasSummableAntilinear (ell2Basis ℕ) S) :
    ∃ S' : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2, (∀ x, S' x = star (S (star x))) ∧
      HasSummableAntilinear (ell2Basis ℕ) S' := by
  let C : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 := starₗᵢ ℝ
  refine ⟨(C.trans S).trans C, fun _ ↦ rfl, hS.congr fun n ↦ ?_⟩
  change _ = ‖star (S (star _)) + Complex.I • star (S (star (Complex.I • _)))‖ ^ 2
  have hδ : star (ell2Basis ℕ n) = ell2Basis ℕ n := by
    refine lp.ext (funext fun m ↦ ?_)
    rw [lp.star_apply, ell2Basis_apply, lp.single_apply]
    obtain rfl | h := eq_or_ne m n <;> simp [*]
  have hI (x : lp (fun _ : ℕ ↦ ℂ) 2) : star (Complex.I • x) = -(Complex.I • star x) := by
    rw [star_smul]
    simp
  have h : star (S (ell2Basis ℕ n)) + -(Complex.I • star (S (Complex.I • ell2Basis ℕ n))) =
      star (S (ell2Basis ℕ n)) + Complex.I • star (S (-(Complex.I • ell2Basis ℕ n))) := by
    have hS (x) : S (-x) = -S x := S.map_neg x
    rw [hS, star_neg, smul_neg]
  rw [← norm_star, star_add, hI, hI, hδ]
  exact congrArg (‖·‖ ^ 2) h

/-- The cut of two branches extends from the vectors localised in an arc to an isometry with a
Hilbert–Schmidt antilinear part onto the sum of the one-particle space and `ℂ`. -/
private theorem exists_twoBranch_extension (J : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (J : Set (OnePoint ℝ)))
    {d : HilbertBasis (ℕ ⊕ ℕ) ℂ TwoBranchL2} (hd : ∀ i, d (.inl i) = .toLp 2 (ell2Basis ℕ i, 0))
    (hd' : ∀ k, d (.inr k) = .toLp 2 (0, ell2Basis ℕ k)) :
    ∃ G : TwoBranchL2 ≃ₗᵢ[ℝ] WithLp 2 (TwoBranchL2 × ℂ), HasSummableAntilinear d G ∧
      ∀ p ∈ twoBranchSpace (J : Set (OnePoint ℝ)), ∀ q, IsTwoBranchPeriodicCut a p q →
        G p = .toLp 2 (q, 0) := by
  obtain ⟨Φ, hΦ⟩ := exists_zeroMode_rearrangement
  obtain ⟨S, hS, hSs⟩ := exists_ramond_extension J ha
  obtain ⟨S', hS', hSs'⟩ := exists_conj (hSs ℕ (ell2Basis ℕ))
  -- The rearrangement is complex linear on the vectors without a coordinate of energy zero.
  have hΦ₀ {p : TwoBranchL2} (h : p.fst 0 = 0) (h' : p.snd 0 = 0) :
      Φ p + Complex.I • Φ (Complex.I • p) = 0 := by
    have hI : Φ (Complex.I • p) = Complex.I • Φ p := by
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hΦ p
      obtain ⟨k₀, k₁, k₂, k₃⟩ := hΦ (Complex.I • p)
      refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext
        (lp.ext (funext fun m ↦ ?_)) (lp.ext (funext fun m ↦ ?_)))) ?_)
      · change (Φ (Complex.I • p)).fst.fst m = Complex.I * (Φ p).fst.fst m
        obtain rfl | hm := Nat.eq_zero_or_pos m
        · rw [k₀, h₀]; simp [h, h']
        · rw [k₁ m hm, h₁ m hm]; simp
      · change (Φ (Complex.I • p)).fst.snd m = Complex.I * (Φ p).fst.snd m
        rw [k₂, h₂]; simp
      · change (Φ (Complex.I • p)).snd = Complex.I * (Φ p).snd
        rw [k₃, h₃]; simp [h, h']
    rw [hI, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
  have hΦs : HasSummableAntilinear d Φ := by
    refine summable_of_ne_finset_zero (s := {.inl 0, .inr 0}) fun i hi ↦ ?_
    refine (congrArg (‖·‖ ^ 2) (hΦ₀ ?_ ?_)).trans (by simp)
    all_goals
      obtain i | i := i
      · have : i ≠ 0 := by rintro rfl; simp at hi
        simp [hd, ell2Basis_apply, lp.single_apply, this.symm]
      · have : i ≠ 0 := by rintro rfl; simp at hi
        simp [hd', ell2Basis_apply, lp.single_apply, this.symm]
  let M : TwoBranchL2 ≃ₗᵢ[ℝ] TwoBranchL2 := .withLpProdCongr 2 S' S
  have hM : HasSummableAntilinear d M := .prodCongr hd hd' hSs' (hSs ℕ _)
  refine ⟨M.trans Φ, summable_antilinear_trans d d M Φ hM hΦs, fun p hp q hq ↦ ?_⟩
  obtain ⟨y, z, hy, hz, -⟩ := id hq
  have hMp : M p = .toLp 2 (star y, z) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (hS _ hp.2 _ hz))
    change S' p.fst = star y
    rw [hS', hS _ hp.1 _ hy]
  rw [LinearIsometryEquiv.trans_apply, hMp]
  exact (isTwoBranchPeriodicCut_iff_rearrangement hΦ hy hz).mp hq

/-! ### The larger arc -/

/-- An arc `I` that does not contain the point at `a` lies in an arc `J` with the same property and
with room for almost complex pairs that are orthogonal to the vectors localised in `I`. -/
private theorem exists_larger_arc (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ (J : ProperArc) (v v' : ℕ → TwoBranchL2), (I : Set (OnePoint ℝ)) ⊆ J ∧
      circleTurnPoint a ∉ (J : Set (OnePoint ℝ)) ∧
      (∀ n, v n ∈ twoBranchSpace (J : Set (OnePoint ℝ)) ∧
        v' n ∈ twoBranchSpace (J : Set (OnePoint ℝ))) ∧
      (∀ n, ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
        (inner ℂ (v n) p).re = 0 ∧ (inner ℂ (v' n) p).re = 0) ∧
      (∀ m n, (inner ℂ (v m) (v n)).re = if m = n then 1 else 0) ∧
      (∀ m n, (inner ℂ (v' m) (v' n)).re = if m = n then 1 else 0) ∧
      (∀ m n, (inner ℂ (v m) (v' n)).re = 0) ∧
      Summable fun n ↦ ‖Complex.I • v n - v' n‖ ^ 2 := by
  obtain ⟨b, c, hbc, hc, hab, hca, rfl⟩ := exists_turns_of_notMem I ha
  obtain ⟨p, q, l, l', hap, hqa, hq, hpb, hcq, hpl, hl, hlq, hdisj⟩ :=
    exists_larger_turns hbc hc hab hca
  have hl' : l' < l + 1 := by linarith
  obtain ⟨g, g', hg, h₁, h₂, h₃, hsum⟩ := exists_almost_complex_pairs hl hl'
  have hdisj' : Disjoint (ProperArc.ofTurnIoo l l' hl hl' : Set (OnePoint ℝ))
      (ProperArc.ofTurnIoo b c hbc hc) := by
    obtain h | h := hdisj
    · exact (ProperArc.disjoint_ofTurnIoo _ _ _ _ h (by linarith)).symm
    · exact ProperArc.disjoint_ofTurnIoo _ _ _ _ h (by linarith)
  have hin (x y : lp (fun _ : ℕ ↦ ℂ) 2) (p : TwoBranchL2) (hy : p.snd = y) :
      (inner ℂ (WithLp.toLp 2 (0, x) : TwoBranchL2) p).re = (inner ℂ x y).re := by
    simp [WithLp.prod_inner_apply, hy]
  have hmem {x} (hx : x ∈ majoranaSpace (circleTurnPoint '' Ioo l l')) :
      (.toLp 2 (0, x) : TwoBranchL2) ∈ twoBranchSpace
        (ProperArc.ofTurnIoo p q (by linarith) hq : Set (OnePoint ℝ)) := by
    refine twoBranchSpace_mono ?_
      (show (.toLp 2 (0, x) : TwoBranchL2) ∈ twoBranchSpace (circleTurnPoint '' Ioo l l') from
        ⟨by simp, hx⟩)
    rw [ProperArc.coe_ofTurnIoo]
    exact image_mono (Ioo_subset_Ioo hpl hlq)
  refine ⟨.ofTurnIoo p q (by linarith) hq, fun n ↦ .toLp 2 (0, g n), fun n ↦ .toLp 2 (0, g' n),
    ?_, ?_, fun n ↦ ⟨hmem (hg n).1, hmem (hg n).2⟩, fun n x hx ↦ ?_,
    fun m n ↦ (hin _ _ _ rfl).trans (h₁ m n), fun m n ↦ (hin _ _ _ rfl).trans (h₂ m n),
    fun m n ↦ (hin _ _ _ rfl).trans (h₃ m n), hsum.congr fun n ↦ ?_⟩
  · rw [ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo]
    exact image_mono (Ioo_subset_Ioo hpb hcq)
  · rw [ProperArc.coe_ofTurnIoo]
    rintro ⟨t, ⟨ht, ht'⟩, h⟩
    obtain ⟨k, rfl⟩ := exists_int_of_circleTurnPoint_eq h
    have h₀ : (0 : ℝ) < k := by linarith
    have h₁ : (k : ℝ) < 1 := by linarith
    norm_cast at h₀ h₁
    lia
  · rw [← ProperArc.coe_ofTurnIoo l l' hl hl'] at hg
    exact ⟨(hin _ _ _ rfl).trans (re_inner_eq_zero_of_disjoint_arcs hdisj' (hg n).1 hx.2),
      (hin _ _ _ rfl).trans (re_inner_eq_zero_of_disjoint_arcs hdisj' (hg n).2 hx.2)⟩
  · rw [← WithLp.norm_toLp_snd 2 (lp (fun _ : ℕ ↦ ℂ) 2)]
    exact congrArg (‖WithLp.toLp 2 ·‖ ^ 2) (Prod.ext (by simp) rfl)

/-! ### The unitary -/

/-- **On every arc the periodic fields of two branches are unitarily equivalent to the antiperiodic
ones.** Let the point at `a` be outside the arc `I`. There is a unitary `W` of the even part of a
Fock representation that carries, for all vectors `p` and `p'` localised in `I` with the cuts `q`
and `q'` at `a`, the product of the fields of `q` and `q'` to the product of the fields of `p` and
`p'`. `module: two-branch-local-equivalence.unitary` -/
theorem IsFockRep.exists_twoBranch_periodic_localisation {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} (hc : IsFockRep c Ω)
    (hj : IsEvenPart c Ω j) (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ W : H ≃ₗᵢ[ℂ] H, ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
      ∀ p' ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ q q', IsTwoBranchPeriodicCut a p q →
        IsTwoBranchPeriodicCut a p' q' → ∀ ξ η, j η = c q (c q' (j ξ)) →
          j (W η) = c p (c p' (j (W ξ))) := by
  obtain ⟨J, v, v', hIJ, haJ, hvJ, hvI, h₁, h₂, h₃, hsum⟩ := exists_larger_arc I ha
  obtain ⟨d, hd, hd'⟩ := (ell2Basis ℕ).exists_prod (ell2Basis ℕ)
  obtain ⟨G, hG, hGJ⟩ := exists_twoBranch_extension J haJ hd hd'
  obtain ⟨R, hR⟩ := exists_isTwoBranchPeriodicCut_iff a
  replace hGJ {p} (hp : p ∈ twoBranchSpace (J : Set (OnePoint ℝ))) : G p = .toLp 2 (R p, 0) :=
    hGJ p hp _ ((hR _ _).mpr rfl)
  -- The cuts of the pairs are almost complex, and orthogonal to the cuts of the vectors of `I`.
  have hRi (x y) : (inner ℂ (R x) (R y)).re = (inner ℂ x y).re := R.inner_map_map x y
  have hRs : Summable fun n ↦ ‖Complex.I • R (v n) - R (v' n)‖ ^ 2 := by
    refine (d.summable_norm_I_smul_sub G.toLinearIsometry.toContinuousLinearMap hG
      (orthonormal_iff_ite.mpr h₁) hsum).congr
      fun n ↦ ?_
    change ‖Complex.I • G (v n) - G (v' n)‖ ^ 2 = _
    rw [hGJ (hvJ n).1, hGJ (hvJ n).2, ← WithLp.norm_toLp_fst 2 TwoBranchL2 ℂ]
    exact congrArg (‖WithLp.toLp 2 ·‖ ^ 2) (Prod.ext rfl (by simp))
  obtain ⟨e, -⟩ := (d.orthonormal.comp _ Equiv.natSumNatEquivNat.symm.injective).exists_hilbertBasis
    fun x hx ↦ d.eq_zero_of_inner_eq_zero fun i ↦ by
      have h := hx (Equiv.natSumNatEquivNat i)
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at h
  obtain ⟨T, hT, hTs⟩ := exists_absorption e (fun n ↦ R (v n)) (fun n ↦ R (v' n))
    (fun m n ↦ (hRi _ _).trans (h₁ m n)) (fun m n ↦ (hRi _ _).trans (h₂ m n))
    (fun m n ↦ (hRi _ _).trans (h₃ m n)) hRs
  obtain ⟨d', Λ, hΛ, hΛT⟩ := exists_absorption_complex e T hTs
  -- The composition agrees with the cut on the vectors localised in `I`.
  have hS {p} (hp : p ∈ twoBranchSpace (I : Set (OnePoint ℝ))) : (G.trans Λ) p = R p := by
    change Λ (G p) = R p
    rw [hGJ (twoBranchSpace_mono hIJ hp)]
    exact hΛT _ (hT _ fun n ↦ ⟨(hRi _ _).trans (hvI n p hp).1, (hRi _ _).trans (hvI n p hp).2⟩)
  have hv₀ : ‖v 0‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp <|
    (inner_self_eq_norm_sq (𝕜 := ℂ) (v 0)).symm.trans ((h₁ 0 0).trans (ite_eq_left rfl))
  obtain ⟨W, hW⟩ := hc.exists_even_localisation hc hj hj (G.trans Λ) d
    (summable_antilinear_trans d d' G Λ hG hΛ) hv₀
    (X := twoBranchSpace (I : Set (OnePoint ℝ))) fun p hp ↦ (hvI 0 p hp).1
  refine ⟨W, fun p hp p' hp' q q' hq hq' ξ η h ↦ hW p hp p' hp' ξ η ?_⟩
  exact h.trans (congrArg₂ (fun u u' ↦ c u (c u' (j ξ)))
    ((hS hp).trans ((hR _ _).mp hq)).symm ((hS hp').trans ((hR _ _).mp hq')).symm)

end CftAnyons
