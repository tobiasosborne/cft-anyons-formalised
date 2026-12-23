/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.RamondVector
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.AntilinearPartSum
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.RamondLocalEquivalence.EvenImplementer
import CftAnyons.Results.Nets.RamondLocalEquivalence.Rotation
import CftAnyons.Results.Nets.RamondOneParticle
import CftAnyons.Results.Nets.SplitRotation

/-!
# On every arc the periodic fermion is unitarily equivalent to the antiperiodic one

Let `I` be an arc and let `a` be a turn whose point is not in `I`. The cut at `a` is a real-linear
isometry of the one-particle vectors that are localised in `I` onto vectors of periodic functions.

## Main results

* `CftAnyons.exists_ramond_extension`: the cut extends from the vectors localised in `I` to a
  real-linear isometry of the one-particle space onto itself with a Hilbert–Schmidt antilinear part.
* `CftAnyons.IsFockRep.exists_even_localisation`: a real-linear isometry between two one-particle
  spaces with a Hilbert–Schmidt antilinear part gives a unitary between the even parts that respects
  the products of two fields of vectors that are orthogonal to one unit vector.
* `CftAnyons.IsFockRep.exists_ramond_localisation`: there is a unitary between the even parts of two
  Fock representations that carries the products of two periodic fields localised in `I` to the
  products of the antiperiodic ones.

## Implementation notes

The extension is `T'⁻¹ ∘ Q⁻¹ ∘ T`. The rotation `Q` undoes the cut on a larger arc `J`, in the first
of two copies. The absorptions `T` and `T'` of a second copy move only almost complex pairs that are
localised in `J` but not in `I`, and the cuts of such pairs.
-/

@[expose] public section

open Set
open scoped ClosedSubmodule

namespace CftAnyons

/-! ### The arcs -/

/-- An arc that does not contain the point at `a` lies over an interval in `[a, a + 1]`. -/
private theorem exists_turns_of_notMem (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ (b c : ℝ) (hbc : b < c) (hc : c < b + 1), a ≤ b ∧ c ≤ a + 1 ∧ I = .ofTurnIoo b c hbc hc := by
  obtain ⟨b, c, hbc, hc, rfl⟩ := I.exists_eq_ofTurnIoo
  rw [ProperArc.coe_ofTurnIoo] at ha
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊b - a⌋ := ⟨_, rfl⟩
  have h₁ : (k : ℝ) ≤ b - a := hk ▸ Int.floor_le _
  have h₂ : b - a < k + 1 := hk ▸ Int.lt_floor_add_one _
  refine ⟨b - k, c - k, by linarith, by linarith, by linarith, ?_, ProperArc.ext ?_⟩
  · by_contra! h
    refine ha ⟨a + (k + 1 : ℤ), ⟨?_, ?_⟩, circleTurnPoint_add_int a _⟩ <;> push_cast <;> linarith
  · rw [ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simpa [sub_eq_add_neg] using circleTurnPoint_add_int t (-k)
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t + k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_add_int t k⟩

/-- An interval `(b, c)` in `[a, a + 1]` lies in an interval `(p, q)` that is shorter than one turn
and has room for an interval `(l, l')` next to `(b, c)`. -/
private theorem exists_larger_turns {a b c : ℝ} (hbc : b < c) (hc : c < b + 1) (hab : a ≤ b)
    (hca : c ≤ a + 1) :
    ∃ p q l l', a ≤ p ∧ q ≤ a + 1 ∧ q < p + 1 ∧ p ≤ b ∧ c ≤ q ∧ p ≤ l ∧ l < l' ∧ l' ≤ q ∧
      (c ≤ l ∨ l' ≤ b) := by
  obtain h | rfl := hca.lt_or_eq
  · exact ⟨b, (c + a + 1) / 2, c, (c + a + 1) / 2, by grind⟩
  · exact ⟨(a + b) / 2, a + 1, (a + b) / 2, b, by grind⟩

/-! ### Hilbert–Schmidt antilinear parts -/

section Antilinear

variable {ι κ h h₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂]
  [InnerProductSpace ℂ h₂]

private theorem summable_antilinear_symm (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂)
    (R : h ≃ₗᵢ[ℝ] h₂) (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    Summable fun k ↦ ‖R.symm (e₂ k) + Complex.I • R.symm (Complex.I • e₂ k)‖ ^ 2 := by
  rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top] at hR ⊢
  rwa [tsum_enorm_antilinear_symm e e₂ R]

private theorem summable_antilinear_trans {h₃ : Type*} [NormedAddCommGroup h₃]
    [InnerProductSpace ℂ h₃] [CompleteSpace h₃] (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂)
    (R : h ≃ₗᵢ[ℝ] h₂) (S : h₂ ≃ₗᵢ[ℝ] h₃)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hS : Summable fun k ↦ ‖S (e₂ k) + Complex.I • S (Complex.I • e₂ k)‖ ^ 2) :
    Summable fun i ↦ ‖(R.trans S) (e i) + Complex.I • (R.trans S) (Complex.I • e i)‖ ^ 2 :=
  summable_antilinear_comp e e₂ R.toLinearIsometry.toContinuousLinearMap
    S.toLinearIsometry.toContinuousLinearMap hR hS

/-- If a real-linear isometry `R` with a Hilbert–Schmidt antilinear part maps `(g n, 0)` to
`(B (g n), 0)`, and the same for `g' n`, then `B` maps nearly complex orthonormal pairs `g n` and
`g' n` to nearly complex pairs. -/
private theorem summable_norm_I_smul_sub [CompleteSpace h]
    (d : HilbertBasis κ ℂ (WithLp 2 (h × h))) (R : WithLp 2 (h × h) ≃ₗᵢ[ℝ] WithLp 2 (h × h))
    (hR : Summable fun k ↦ ‖R (d k) + Complex.I • R (Complex.I • d k)‖ ^ 2) {B : h → h}
    {g g' : ℕ → h} (hg : ∀ m n, (inner ℂ (g m) (g n)).re = if m = n then 1 else 0)
    (hs : Summable fun n ↦ ‖Complex.I • g n - g' n‖ ^ 2)
    (h₁ : ∀ n, R (.toLp 2 (g n, 0)) = .toLp 2 (B (g n), 0))
    (h₂ : ∀ n, R (.toLp 2 (g' n, 0)) = .toLp 2 (B (g' n), 0)) :
    Summable fun n ↦ ‖Complex.I • B (g n) - B (g' n)‖ ^ 2 := by
  have hv : Orthonormal ℝ fun n ↦ (WithLp.toLp 2 (g n, 0) : WithLp 2 (h × h)) := by
    refine orthonormal_iff_ite.mpr fun m n ↦ ?_
    rw [ClosedSubmodule.inner_real_eq_re_inner, WithLp.prod_inner_apply]
    simpa using hg m n
  have hD := d.summable_antilinear_of_orthonormal R.toLinearIsometry.toContinuousLinearMap hR hv
  refine ((hD.add hs).mul_left 2).of_nonneg_of_le (fun n ↦ sq_nonneg _) fun n ↦ ?_
  have hfst (x : h) : ‖(WithLp.toLp 2 (x, 0) : WithLp 2 (h × h))‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hI (x : h) : Complex.I • (WithLp.toLp 2 (x, 0) : WithLp 2 (h × h)) =
      .toLp 2 (Complex.I • x, 0) := congrArg (WithLp.toLp 2) (Prod.ext rfl (smul_zero _))
  have hsub (x y : h) : (WithLp.toLp 2 (x, 0) : WithLp 2 (h × h)) - .toLp 2 (y, 0) =
      .toLp 2 (x - y, 0) := congrArg (WithLp.toLp 2) (Prod.ext rfl (sub_zero _))
  let u : WithLp 2 (h × h) := .toLp 2 (g n, 0)
  let u' : WithLp 2 (h × h) := .toLp 2 (g' n, 0)
  have hu : Complex.I • R u - R u' =
      Complex.I • (R u + Complex.I • R (Complex.I • u)) + R (Complex.I • u - u') := by
    rw [map_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hu₁ : ‖Complex.I • R u - R u'‖ = ‖Complex.I • B (g n) - B (g' n)‖ := by
    rw [h₁, h₂, hI, hsub, hfst]
  have hu₂ : ‖R (Complex.I • u - u')‖ = ‖Complex.I • g n - g' n‖ := by
    rw [R.norm_map, hI, hsub, hfst]
  have hle := norm_add_le (Complex.I • (R u + Complex.I • R (Complex.I • u)))
    (R (Complex.I • u - u'))
  rw [← hu, hu₁, hu₂, norm_smul, Complex.norm_I, one_mul] at hle
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans add_sq_le

end Antilinear

/-! ### The extension of the cut -/

/-- **The cut on an arc extends to the whole one-particle space.** If the point at `a` is not in the
arc `I`, there is a real-linear isometry `S` of the one-particle space onto itself that sends every
vector localised in `I` to its cut at `a`, and whose antilinear part is Hilbert–Schmidt.
`module: ramond-local-equivalence.one_particle` -/
theorem exists_ramond_extension (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ S : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y, IsRamondCut a x y → S x = y) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun i ↦ ‖S (e i) + Complex.I • S (Complex.I • e i)‖ ^ 2 := by
  obtain ⟨b, c, hbc, hc, hab, hca, rfl⟩ := exists_turns_of_notMem I ha
  obtain ⟨p, q, l, l', hap, hqa, hq, hpb, hcq, hpl, hl, hlq, hdisj⟩ :=
    exists_larger_turns hbc hc hab hca
  have hl' : l' < l + 1 := by linarith
  -- The pairs are localised in the larger arc and orthogonal to the vectors localised in `I`.
  obtain ⟨g, g', hg, h₁, h₂, h₃, hsum⟩ := exists_almost_complex_pairs hl hl'
  have hmono {s t : ℝ} (hs : p ≤ s) (ht : t ≤ q) : majoranaSpace (circleTurnPoint '' Ioo s t) ≤
      majoranaSpace (circleTurnPoint '' Ioo p q) :=
    majoranaSpace_mono (by
      rw [sdiff_eq_empty.mpr (image_mono (Ioo_subset_Ioo hs ht))]; exact finite_empty)
  have hdisj' : Disjoint (ProperArc.ofTurnIoo l l' hl hl' : Set (OnePoint ℝ))
      (ProperArc.ofTurnIoo b c hbc hc) := by
    obtain h | h := hdisj
    · exact (ProperArc.disjoint_ofTurnIoo _ _ _ _ h (by linarith)).symm
    · exact ProperArc.disjoint_ofTurnIoo _ _ _ _ h (by linarith)
  have horth {x} (hx : x ∈ majoranaSpace (ProperArc.ofTurnIoo b c hbc hc : Set (OnePoint ℝ)))
      (n : ℕ) : (inner ℂ (g n) x).re = 0 ∧ (inner ℂ (g' n) x).re = 0 := by
    rw [← ProperArc.coe_ofTurnIoo l l' hl hl'] at hg
    exact ⟨re_inner_eq_zero_of_disjoint_arcs hdisj' (hg n).1 hx,
      re_inner_eq_zero_of_disjoint_arcs hdisj' (hg n).2 hx⟩
  obtain ⟨T, hT, hTs⟩ := exists_absorption (ell2Basis ℕ) g g' h₁ h₂ h₃ hsum
  obtain ⟨Q, hQ, d, hQs⟩ := exists_ramond_rotation hap (by linarith) hqa hq
  obtain ⟨B, hB, -⟩ := exists_isRamondCut_iff a
  have hP {x} (hx : x ∈ majoranaSpace (circleTurnPoint '' Ioo p q)) :
      Q.symm (.toLp 2 (x, 0)) = .toLp 2 (B x, 0) :=
    (Q.symm_apply_eq).mpr (hQ x hx _ ((hB _ _).mpr rfl)).symm
  have hPs := summable_antilinear_symm d d Q hQs
  -- The absorption on the side of the periodic functions.
  have hBi (x y) : (inner ℂ (B x) (B y)).re = (inner ℂ x y).re := B.inner_map_map x y
  have hgJ (n) := hmono hpl hlq (hg n).1
  have hgJ' (n) := hmono hpl hlq (hg n).2
  obtain ⟨T', hT', hTs'⟩ := exists_absorption (ell2Basis ℕ) (fun n ↦ B (g n)) (fun n ↦ B (g' n))
    (fun m n ↦ (hBi _ _).trans (h₁ m n)) (fun m n ↦ (hBi _ _).trans (h₂ m n))
    (fun m n ↦ (hBi _ _).trans (h₃ m n))
    (summable_norm_I_smul_sub d Q.symm hPs h₁ hsum (fun n ↦ hP (hgJ n)) fun n ↦ hP (hgJ' n))
  have hS := summable_antilinear_trans (ell2Basis ℕ) d (T.trans Q.symm) T'.symm
    (summable_antilinear_trans (ell2Basis ℕ) d T Q.symm hTs hPs)
    (summable_antilinear_symm (ell2Basis ℕ) d T' hTs')
  refine ⟨(T.trans Q.symm).trans T'.symm, fun x hx y hxy ↦ ?_, fun ι e ↦ ?_⟩
  · obtain rfl := (hB x y).mp hxy
    have hxJ := hmono hpb hcq (ProperArc.coe_ofTurnIoo b c hbc hc ▸ hx)
    have hTB : T' (B x) = .toLp 2 (B x, 0) :=
      hT' _ fun n ↦ ⟨(hBi _ _).trans (horth hx n).1, (hBi _ _).trans (horth hx n).2⟩
    change T'.symm (Q.symm (T x)) = B x
    rw [hT x (horth hx), hP hxJ, ← hTB, T'.symm_apply_apply]
  · rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top] at hS ⊢
    exact (tsum_enorm_antilinear_eq e (ell2Basis ℕ)
      ((T.trans Q.symm).trans T'.symm).toLinearIsometry.toContinuousLinearMap).trans_ne hS

/-! ### The unitary -/

/-- **An even unitary for the products of two fields.** Let `S` be a real-linear isometry between
two one-particle spaces with a Hilbert–Schmidt antilinear part, and let `X` be a set of vectors that
are orthogonal to a unit vector `g` for the real inner product. There is a unitary `W` between the
even parts that carries the product of the fields of `S x` and `S x'` to that of the fields of `x`
and `x'` for all `x` and `x'` in `X`.
`module: ramond-local-equivalence.even_localisation` -/
theorem IsFockRep.exists_even_localisation {h h₂ F F₂ H H₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (S : h ≃ₗᵢ[ℝ] h₂) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hS : Summable fun i ↦ ‖S (e i) + Complex.I • S (Complex.I • e i)‖ ^ 2) {g : h}
    (hg : ‖g‖ = 1) {X : Set h} (hX : ∀ x ∈ X, (inner ℂ g x).re = 0) :
    ∃ W : H₂ ≃ₗᵢ[ℂ] H, ∀ x ∈ X, ∀ x' ∈ X, ∀ ξ η, j₂ η = c₂ (S x) (c₂ (S x') (j₂ ξ)) →
      j (W η) = c x (c x' (j (W ξ))) := by
  obtain ⟨U, V, hV, hU⟩ := hc.exists_even_implementer hc₂ hj hj₂ S e hS hg
  refine ⟨V.symm, fun x hx x' hx' ξ η h ↦ U.injective ?_⟩
  rw [← hV, V.apply_symm_apply, h, hU x x' (hX x hx) (hX x' hx'), ← hV, V.apply_symm_apply]

/-- **On every arc the periodic fermion is unitarily equivalent to the antiperiodic one.** Let two
Fock representations with their even parts be given, and let the point at `a` be outside the arc
`I`. There is a unitary `W` between the even parts that carries, for all vectors `x` and `x'`
localised in `I` with the cuts `y` and `y'` at `a`, the product of the fields of `y` and `y'` to the
product of the fields of `x` and `x'`. `module: ramond-local-equivalence.unitary` -/
theorem IsFockRep.exists_ramond_localisation {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {F₂ K : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ W : K ≃ₗᵢ[ℂ] H, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a x y →
        IsRamondCut a x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
          j (W η) = c x (c x' (j (W ξ))) := by
  obtain ⟨S, hS, hSs⟩ := exists_ramond_extension I ha
  obtain ⟨g, hg, -, -, hg₁, -⟩ := exists_almost_complex_pair I.compl one_pos
  obtain ⟨W, hW⟩ := hc.exists_even_localisation hc₂ hj hj₂ S (ell2Basis ℕ) (hSs ℕ _) hg₁
    (X := majoranaSpace (I : Set (OnePoint ℝ)))
    fun x hx ↦ re_inner_eq_zero_of_disjoint_arcs I.disjoint_compl.symm hg hx
  refine ⟨W, fun x hx x' hx' y y' hy hy' ξ η h ↦ hW x hx x' hx' ξ η ?_⟩
  obtain rfl := hS x hx y hy
  obtain rfl := hS x' hx' y' hy'
  exact h

end CftAnyons
