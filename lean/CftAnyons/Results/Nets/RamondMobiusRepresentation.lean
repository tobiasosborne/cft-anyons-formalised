/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Results.Nets.RamondMobiusRepresentation.Action
import CftAnyons.Defs.CayleyDisc
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisRange
import CftAnyons.ForMathlib.InvariantClosureProjection
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.MobiusCoverCocycle
import CftAnyons.Results.Nets.RamondVacuumOrbit

/-!
# The covering group of the Möbius group acts on the periodic fermion

Let `r` be the action of the covering group on the periodic one-particle vectors, `l` the logarithm
of the denominator and `Φ` the orbit of the vacuum. The vector `ω g = exp (-l g 0 / 8) • Φ (g 0)` is
a vacuum of the field `c₂ ∘ r g`, so there is one unitary `U g` that maps the vacuum to `ω g` and
intertwines the field with `r g`. The products `U g * U g'` and `U (g * g')` differ by a phase. The
inner products of the vectors `ω g` are invariant under the group, and this gives the phase one. The
rotation by `x` turns multiplies the vacuum by `exp (2πix/16)`. The operators commute with the
parity, so they restrict to the even part.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ComplexConjugate

namespace CftAnyons

namespace IsFockRep

variable {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]

/-! ### The field moved by a real-linear isometry -/

section field

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] {c : h →ₗ[ℝ] (F₂ →L[ℂ] F₂)}
  {Ω : F₂} (hc : IsFockRep c Ω)

include hc

/-- Every nonzero vector is cyclic for the field, because the field is irreducible. -/
private theorem dense_adjoin_apply {x : F₂} (hx : x ≠ 0) :
    Dense ((fun T : F₂ →L[ℂ] F₂ ↦ T x) ''
      (Algebra.adjoin ℂ (Set.range c) : Set (F₂ →L[ℂ] F₂))) := by
  let A := Algebra.adjoin ℂ (Set.range c)
  let W : Submodule ℂ F₂ := A.toSubmodule.map (ContinuousLinearMap.apply ℂ F₂ x).toLinearMap
  have hW (f) : ∀ v ∈ W, c f v ∈ W := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨c f * T, A.mul_mem (Algebra.subset_adjoin ⟨f, rfl⟩) hT, rfl⟩
  have hxW : x ∈ W.topologicalClosure := W.le_topologicalClosure ⟨1, one_mem A, rfl⟩
  obtain ⟨z, hz⟩ := hc.eq_smul_one (T := W.topologicalClosure.starProjection) fun f ↦
    ContinuousLinearMap.ext fun v ↦ Submodule.starProjection_topologicalClosure_apply_comm (hW f)
      ((hc.isSelfAdjoint f).adjoint_eq.symm ▸ hW f) v
  have hz₁ : z = 1 := by
    have h₁ := DFunLike.congr_fun hz x
    rw [Submodule.starProjection_eq_self_iff.2 hxW, smul_apply, one_apply_eq_self] at h₁
    exact smul_left_injective ℂ hx (by simpa using h₁.symm)
  change Dense (W : Set F₂)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro v _
  rw [← Submodule.starProjection_eq_self_iff, hz, hz₁, one_smul, one_apply_eq_self]

/-- The field `c ∘ r` with a unit vector that its annihilation parts map to zero is a Fock
representation. -/
private theorem comp_isometryEquiv (r : h ≃ₗᵢ[ℝ] h) {x : F₂} (hx : ‖x‖ = 1)
    (hr : ∀ y, c (r y) x + Complex.I • c (r (Complex.I • y)) x = 0) :
    IsFockRep (c ∘ₗ r.toLinearEquiv.toLinearMap) x := by
  refine ⟨fun f ↦ hc.isSelfAdjoint _, fun f ↦ ?_, hr, hx, ?_⟩
  · exact (hc.mul_self (r f)).trans (by rw [r.norm_map])
  · have hr' : Set.range (c ∘ₗ r.toLinearEquiv.toLinearMap) = Set.range c :=
      r.surjective.range_comp c
    rw [hr']
    exact hc.dense_adjoin_apply (by rintro rfl; simp at hx)

end field

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}

/-! ### The moved vacuum -/

private theorem discAct_zero_mem (g : mobiusCover) : discAct g.1.1 0 ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using norm_discAct_lt_one g.1.1 (w := 0) (by simp)

private theorem continuous_discAct_zero : Continuous fun g : mobiusCover ↦ discAct g.1.1 0 := by
  have hm : Continuous fun g : mobiusCover ↦ g.1.1 := by
    have h : Continuous fun g : mobiusCover ↦ (g.1.1, g.1.2 0) := continuous_induced_dom
    exact h.fst
  have hA := continuous_cayleyA.comp hm
  have hB := continuous_cayleyB.comp hm
  refine Continuous.div ?_ ?_ fun g ↦ discAct_denom_ne_zero g.1.1 (by simp)
  · exact (hA.mul continuous_const).add hB
  · exact ((Complex.continuous_conj.comp hB).mul continuous_const).add
      (Complex.continuous_conj.comp hA)

private theorem discAct_rot_zero (x : ℝ) : discAct (mobiusCover.rot x).1.1 0 = 0 := by
  have h : cayleyB (mobiusCover.rot x).1.1 = 0 := by
    apply Complex.ext <;> simp [cayleyB, mobiusCover.rot]
  simp [discAct, h]

private theorem rot_zero : mobiusCover.rot 0 = 1 := by simpa using mobiusCover.rot_add 0 0

/-- The images `ω g` of the vacuum. They depend continuously on `g`, are even unit vectors, and are
annihilated by the moved field. Their inner products are invariant and not zero. -/
private theorem exists_vacuum (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K →ₗᵢ[ℂ] F₂}
    (hΦ : ∃ Φ : ℂ → F₂, Φ 0 = Ω₂ ∧ ContinuousOn Φ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ w ∈ Set.range j₂) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, inner ℂ (Φ w) (Φ z) =
        Complex.exp (-(1 / 8) * Complex.log (1 - starRingEnd ℂ w * z))) ∧
      ∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          c₂ (r y) (Φ (discAct g.1.1 0)) +
            Complex.I • c₂ (r (Complex.I • y)) (Φ (discAct g.1.1 0)) = 0) :
    ∃ ω : mobiusCover → F₂, Continuous ω ∧ (∀ g, ω g ∈ Set.range j₂) ∧ (∀ g, ‖ω g‖ = 1) ∧
      (∀ x : ℝ, ω (mobiusCover.rot x) =
        Complex.exp (2 * Real.pi * (1 / 16) * x * Complex.I) • Ω₂) ∧
      (∀ g h, inner ℂ (ω g) (ω h) ≠ 0) ∧
      (∀ g g₁ g₂, inner ℂ (ω (g * g₁)) (ω (g * g₂)) = inner ℂ (ω g₁) (ω g₂)) ∧
      ∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y,
          c₂ (r y) (ω g) + Complex.I • c₂ (r (Complex.I • y)) (ω g) = 0 := by
  obtain ⟨Φ, hΦ₀, hΦc, hΦj, hΦi, hΦa⟩ := hΦ
  obtain ⟨l, hlc, -, hlm, hlr, hll⟩ := mobiusCover.exists_log_cocycle
  have h₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  let ω (g : mobiusCover) : F₂ := Complex.exp (-(l g 0) / 8) • Φ (discAct g.1.1 0)
  have hωr (x : ℝ) : ω (mobiusCover.rot x) =
      Complex.exp (2 * Real.pi * (1 / 16) * x * Complex.I) • Ω₂ := by
    simp only [ω, discAct_rot_zero, hΦ₀, hlr x 0 h₀]
    congr 2
    ring
  have hωi (g h : mobiusCover) : inner ℂ (ω g) (ω h) = Complex.exp (-(1 / 8) *
      (conj (l g 0) + l h 0 +
        Complex.log (1 - conj (discAct g.1.1 0) * discAct h.1.1 0))) := by
    simp only [ω, inner_smul_left, inner_smul_right]
    rw [hΦi _ (discAct_zero_mem g) _ (discAct_zero_mem h), ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_neg, map_ofNat]
    ring
  have hωm (g g₁ g₂ : mobiusCover) :
      inner ℂ (ω (g * g₁)) (ω (g * g₂)) = inner ℂ (ω g₁) (ω g₂) := by
    have hd (h : mobiusCover) : discAct (g * h).1.1 0 = discAct g.1.1 (discAct h.1.1 0) :=
      discAct_mul g.1.1 h.1.1 (by simp)
    rw [hωi, hωi, hd, hd, hll g _ (discAct_zero_mem g₁) _ (discAct_zero_mem g₂), hlm g g₁ 0 h₀,
      hlm g g₂ 0 h₀, map_add]
    congr 1
    ring
  have hω₁ : ω 1 = Ω₂ := by simpa [rot_zero] using hωr 0
  refine ⟨ω, ?_, fun g ↦ ?_, fun g ↦ ?_, hωr, fun g h ↦ hωi g h ▸ Complex.exp_ne_zero _, hωm,
    fun g r hr y ↦ ?_⟩
  · refine Continuous.smul
      (Complex.continuous_exp.comp (Continuous.div_const (Continuous.neg ?_) _))
      (hΦc.comp_continuous continuous_discAct_zero discAct_zero_mem)
    exact hlc.comp_continuous (f := fun g : mobiusCover ↦ (g, (0 : ℂ)))
      (continuous_id.prodMk continuous_const) fun g ↦ ⟨Set.mem_univ _, h₀⟩
  · obtain ⟨k, hk⟩ := hΦj _ (discAct_zero_mem g)
    exact ⟨Complex.exp (-(l g 0) / 8) • k, by rw [map_smul, hk]⟩
  · have h := hωm g 1 1
    rw [mul_one, hω₁] at h
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, ← norm_eq_sqrt_re_inner, hc₂.norm_vacuum]
  · have h := congrArg (Complex.exp (-(l g 0) / 8) • ·) (hΦa g r hr y)
    simp only [smul_add, smul_zero] at h
    simp only [ω, map_smul]
    rwa [smul_comm Complex.I]

/-! ### The representation on the whole space -/

/-- The representation on the whole space, given the orbit `Φ` of the vacuum in an even part `j₂`.
The vectors `b S` with an even number of elements are in the range of `j₂`, the others are
orthogonal to it. -/
private theorem exists_whole_of_orbit [CompleteSpace K] (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K →ₗᵢ[ℂ] F₂}
    (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (hΦ : ∃ Φ : ℂ → F₂, Φ 0 = Ω₂ ∧ ContinuousOn Φ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ w ∈ Set.range j₂) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, inner ℂ (Φ w) (Φ z) =
        Complex.exp (-(1 / 8) * Complex.log (1 - starRingEnd ℂ w * z))) ∧
      ∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          c₂ (r y) (Φ (discAct g.1.1 0)) +
            Complex.I • c₂ (r (Complex.I • y)) (Φ (discAct g.1.1 0)) = 0) :
    ∃ (V : mobiusCover →* unitary (F₂ →L[ℂ] F₂)) (b : HilbertBasis (Finset ℕ) ℂ F₂),
      ((∀ ξ : F₂, Continuous fun g ↦ (V g : F₂ →L[ℂ] F₂) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y, (V g : F₂ →L[ℂ] F₂) * c₂ y = c₂ (r y) * (V g : F₂ →L[ℂ] F₂)) ∧
      (∀ P : F₂ →L[ℂ] F₂, P Ω₂ = Ω₂ → (∀ y, P * c₂ y = -(c₂ y * P)) →
        ∀ g, Commute P (V g : F₂ →L[ℂ] F₂)) ∧
      ∀ (x : ℝ) (S : Finset ℕ), (V (mobiusCover.rot x) : F₂ →L[ℂ] F₂) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S, n : ℕ) + 1 / 16) * x * Complex.I) • b S) ∧
      ∀ S : Finset ℕ, (Even S.card → b S ∈ Set.range j₂) ∧
        (¬ Even S.card → b S ∈ (LinearMap.range j₂.toLinearMap)ᗮ) := by
  obtain ⟨r, hr, hrc, -⟩ := mobiusCover.exists_isRamondAction
  obtain ⟨ω, hωc, hωj, hωn, hωr, hω₀, hωm, hωa⟩ := hc₂.exists_vacuum hΦ
  have hω₁ : ω 1 = Ω₂ := by simpa [rot_zero] using hωr 0
  let r' (g : mobiusCover) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (r g).toContinuousLinearEquiv
  have hr' (g) : IsRamondAction g (r' g) := (hr g _).mpr fun _ ↦ rfl
  choose U hU using fun g ↦ (hc₂.existsUnique_equiv
    (hc₂.comp_isometryEquiv (r g) (hωn g) (hωa g _ (hr' g))) (.refl ℂ _)).exists
  have hUΩ (g) : U g Ω₂ = ω g := (hU g).1
  have hUc (g y x) : U g (c₂ y x) = c₂ (r g y) (U g x) := (hU g).2 y x
  -- the phase of a product is one
  have hUm (g h : mobiusCover) : U (g * h) = U g * U h := by
    obtain ⟨z, hz⟩ := hc₂.eq_smul_one
      (T := (((U h).trans (U g)).trans (U (g * h)).symm : F₂ →L[ℂ] F₂)) fun f ↦
        ContinuousLinearMap.ext fun x ↦ (U (g * h)).injective (by
          change U (g * h) ((U (g * h)).symm (U g (U h (c₂ f x)))) =
            U (g * h) (c₂ f ((U (g * h)).symm (U g (U h x))))
          rw [LinearIsometryEquiv.apply_symm_apply, hUc h, hUc g, hUc (g * h),
            LinearIsometryEquiv.apply_symm_apply, map_mul]
          rfl)
    have hz' (x : F₂) : U g (U h x) = z • U (g * h) x := by
      simpa using congrArg (U (g * h)) (DFunLike.congr_fun hz x)
    have h₁ : inner ℂ (ω g) (ω (g * h)) = z * inner ℂ (ω g) (ω (g * h)) := by
      have h₂ := hωm g 1 h
      rw [mul_one] at h₂
      rw [← inner_smul_right, ← hUΩ (g * h), ← hz', hUΩ, hUΩ, h₂, hω₁, ← hUΩ g,
        (U g).inner_map_map]
    have hz₁ : z = 1 := (mul_eq_right₀ (hω₀ g (g * h))).mp h₁.symm
    exact LinearIsometryEquiv.ext fun x ↦ by simpa [hz₁] using (hz' x).symm
  let V : mobiusCover →* unitary (F₂ →L[ℂ] F₂) :=
    Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (MonoidHom.mk' U hUm)
  have hV (g x) : (V g : F₂ →L[ℂ] F₂) x = U g x := rfl
  obtain ⟨b, -, hbj, hbu⟩ := hc₂.exists_occupation_basis (ell2Basis ℕ)
  refine ⟨V, b, ⟨fun ξ ↦ ?_, fun g s hs y ↦ ?_, fun P hP hPc g ↦ ?_, fun x S ↦ ?_⟩, hbj j₂ hj₂⟩
  · let W : Submodule ℂ F₂ :=
      { carrier := {x | Continuous fun g ↦ U g x}
        add_mem' := fun hx hy ↦ (hx.add hy).congr fun g ↦ (map_add (U g) _ _).symm
        zero_mem' := continuous_const.congr fun g ↦ (map_zero (U g)).symm
        smul_mem' := fun z x hx ↦ (hx.const_smul z).congr fun g ↦ (map_smul (U g) z x).symm }
    have hc : Continuous c₂ :=
      (AddMonoidHomClass.isometry_of_norm c₂ hc₂.norm_apply).continuous
    refine LinearIsometryEquiv.continuous_apply_of_dense (U := U)
      (hc₂.dense_of_forall_mem (W := W) (hωc.congr fun g ↦ (hUΩ g).symm) fun f x hx ↦ ?_)
      (fun x hx ↦ hx) ξ
    exact ((hc.comp (hrc f)).clm_apply hx).congr fun g ↦ (hUc g f x).symm
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change U g (c₂ y x) = c₂ (s y) (U g x)
    rw [hUc, (hr g s).mp hs]
  · refine hc₂.ext_of_intertwine (V := P * (V g : F₂ →L[ℂ] F₂)) (W := (V g : F₂ →L[ℂ] F₂) * P)
      ?_ (fun y x ↦ -c₂ (r g y) x) (fun y x ↦ ?_) fun y x ↦ ?_
    · change P (U g Ω₂) = U g (P Ω₂)
      rw [hP, hUΩ]
      exact (hc₂.mem_range_iff hj₂ hP hPc (ω g)).1.mp (hωj g)
    · change P (U g (c₂ y x)) = -c₂ (r g y) (P (U g x))
      rw [hUc]
      exact DFunLike.congr_fun (hPc (r g y)) (U g x)
    · change U g (P (c₂ y x)) = -c₂ (r g y) (U g (P x))
      rw [show P (c₂ y x) = -c₂ y (P x) from DFunLike.congr_fun (hPc y) x, map_neg, hUc]
  · have hrx := mobiusCover.isRamondAction_rot_apply (hr' (mobiusCover.rot x))
    let u : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      { toFun := r (mobiusCover.rot x)
        map_add' := map_add _
        map_smul' := fun z y ↦ by
          ext n
          refine (hrx (z • y) n).trans ?_
          change _ * (z * y n) = z * r' (mobiusCover.rot x) y n
          rw [hrx]
          ring }
    let a := Complex.exp (2 * Real.pi * (1 / 16) * x * Complex.I)
    have ha : a ≠ 0 := Complex.exp_ne_zero _
    have h := hbu u (fun n ↦ Complex.exp (2 * Real.pi * n * x * Complex.I))
      (a⁻¹ • (V (mobiusCover.rot x) : F₂ →L[ℂ] F₂)) (fun n ↦ ?_) ?_ (fun f ↦ ?_) S
    · rw [smul_apply, inv_smul_eq_iff₀ ha, ← Complex.exp_sum, smul_smul, ← Complex.exp_add] at h
      rw [h]
      congr 2
      push_cast
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      ring
    · ext m
      refine (hrx _ m).trans ?_
      rw [ell2Basis_apply]
      change _ = Complex.exp _ * (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) m
      obtain rfl | hm := eq_or_ne m n
      · rfl
      · simp [lp.single_apply, hm]
    · rw [smul_apply, hV, hUΩ, hωr, inv_smul_smul₀ ha]
    · refine ContinuousLinearMap.ext fun y ↦ ?_
      change a⁻¹ • U _ (c₂ f y) = c₂ (r _ f) (a⁻¹ • U _ y)
      rw [hUc, map_smul]

/-! ### The even part -/

/-- The representation on the even part, given the orbit `Φ` of the vacuum. -/
private theorem exists_even_of_orbit [CompleteSpace K] (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K →ₗᵢ[ℂ] F₂}
    (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (hΦ : ∃ Φ : ℂ → F₂, Φ 0 = Ω₂ ∧ ContinuousOn Φ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ w ∈ Set.range j₂) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, inner ℂ (Φ w) (Φ z) =
        Complex.exp (-(1 / 8) * Complex.log (1 - starRingEnd ℂ w * z))) ∧
      ∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          c₂ (r y) (Φ (discAct g.1.1 0)) +
            Complex.I • c₂ (r (Complex.I • y)) (Φ (discAct g.1.1 0)) = 0) :
    ∃ (V : mobiusCover →* unitary (K →L[ℂ] K))
        (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K),
      (∀ ξ : K, Continuous fun g ↦ (V g : K →L[ℂ] K) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y y' ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
          j₂ ((V g : K →L[ℂ] K) η) = c₂ (r y) (c₂ (r y') (j₂ ((V g : K →L[ℂ] K) ξ)))) ∧
      ∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}),
        (V (mobiusCover.rot x) : K →L[ℂ] K) (b S) =
          Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S := by
  obtain ⟨U, a, ⟨hUc, hUi, hUP, hUr⟩, ha⟩ := hc₂.exists_whole_of_orbit hj₂ hΦ
  obtain ⟨P, -, -, hP, hPc⟩ := hc₂.exists_parity
  obtain ⟨b, hb⟩ := a.exists_of_mem_range_or_orthogonal j₂ ha
  have hinv (g : mobiusCover) (x : K) : ∃ y, j₂ y = (U g : F₂ →L[ℂ] F₂) (j₂ x) := by
    refine (hc₂.mem_range_iff hj₂ hP hPc _).1.mpr ?_
    refine (DFunLike.congr_fun (hUP P hP hPc g).eq (j₂ x)).trans ?_
    exact congrArg (U g : F₂ →L[ℂ] F₂) ((hc₂.mem_range_iff hj₂ hP hPc _).1.mp ⟨x, rfl⟩)
  obtain ⟨R, hR⟩ := j₂.exists_monoidHom_apply_eq
    (Unitary.linearIsometryEquiv.toMonoidHom.comp U) hinv
  let V : mobiusCover →* unitary (K →L[ℂ] K) := Unitary.linearIsometryEquiv.symm.toMonoidHom.comp R
  have hV (g : mobiusCover) (x : K) :
      j₂ ((V g : K →L[ℂ] K) x) = (U g : F₂ →L[ℂ] F₂) (j₂ x) := hR g x
  refine ⟨V, b, fun ξ ↦ ?_, fun g r hr y y' ξ η h ↦ ?_, fun x S ↦ j₂.injective ?_⟩
  · rw [j₂.isometry.isEmbedding.continuous_iff]
    exact (hUc (j₂ ξ)).congr fun g ↦ (hV g ξ).symm
  · have hU (y x) : (U g : F₂ →L[ℂ] F₂) (c₂ y x) = c₂ (r y) ((U g : F₂ →L[ℂ] F₂) x) :=
      DFunLike.congr_fun (hUi g r hr y) x
    rw [hV, hV, h, hU, hU]
  · rw [hV, hb, map_smul, hb, hUr]

end IsFockRep

/-! ### The two representations -/

open mobiusCover

/-- **The covering group of the Möbius group acts on the periodic fermion.** On the space `F₂` of a
Fock representation there is a strongly continuous unitary representation of the covering group that
moves the fields by the action on the periodic one-particle vectors and commutes with the parity. In
a Hilbert basis indexed by the finite sets `S` of modes, the rotation by `x` turns is multiplication
by `exp (2πi x (∑ n ∈ S, n + 1/16))`. `module: ramond-mobius-representation.whole` -/
theorem IsFockRep.exists_ramond_representation_whole
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) :
    ∃ (V : mobiusCover →* unitary (F₂ →L[ℂ] F₂)) (b : HilbertBasis (Finset ℕ) ℂ F₂),
      (∀ ξ : F₂, Continuous fun g ↦ (V g : F₂ →L[ℂ] F₂) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y, (V g : F₂ →L[ℂ] F₂) * c₂ y = c₂ (r y) * (V g : F₂ →L[ℂ] F₂)) ∧
      (∀ P : F₂ →L[ℂ] F₂, P Ω₂ = Ω₂ → (∀ y, P * c₂ y = -(c₂ y * P)) →
        ∀ g, Commute P (V g : F₂ →L[ℂ] F₂)) ∧
      ∀ (x : ℝ) (S : Finset ℕ), (V (rot x) : F₂ →L[ℂ] F₂) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S, n : ℕ) + 1 / 16) * x * Complex.I) • b S := by
  obtain ⟨K, _, _, _, j₂, hj₂⟩ := hc₂.exists_isEvenPart
  obtain ⟨V, b, h, -⟩ := hc₂.exists_whole_of_orbit hj₂ (hc₂.exists_ramond_orbit hj₂)
  exact ⟨V, b, h⟩

/-- **The covering group of the Möbius group acts on the even part of the periodic fermion** with
lowest weight `1/16`. The representation moves the products of two fields by the action on the
periodic one-particle vectors. In a Hilbert basis indexed by the finite sets `S` of modes with an
even number of elements, the rotation by `x` turns is multiplication by
`exp (2πi x (∑ n ∈ S, n + 1/16))`. `module: ramond-mobius-representation.exists` -/
theorem IsFockRep.exists_ramond_representation
    {F₂ K : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) :
    ∃ (V : mobiusCover →* unitary (K →L[ℂ] K)) (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K),
      (∀ ξ : K, Continuous fun g ↦ (V g : K →L[ℂ] K) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y y' ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
          j₂ ((V g : K →L[ℂ] K) η) = c₂ (r y) (c₂ (r y') (j₂ ((V g : K →L[ℂ] K) ξ)))) ∧
      ∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}), (V (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S :=
  hc₂.exists_even_of_orbit hj₂ (hc₂.exists_ramond_orbit hj₂)

end CftAnyons
