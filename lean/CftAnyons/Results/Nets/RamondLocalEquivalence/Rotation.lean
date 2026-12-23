/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RamondVector
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import CftAnyons.ForMathlib.AddCircleIntervalAe
import CftAnyons.ForMathlib.AntiperiodicPlateau
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.LpContinuousMul
import CftAnyons.Results.Nets.RamondLocalEquivalence.Coordinates
import CftAnyons.Results.Nets.RamondOneParticle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The rotation between the periodic and the antiperiodic one-particle vectors

Let `α` be a smooth function with `α (t + 1) = -α t` that is `π / 2` on `[p, q]`. Then `cos α` and
`σ t = exp (-π i t) * sin (α t)` have period one, and `|cos α|² + |σ|² = 1`. The matrix with the
rows `(σ, cos α)` and `(cos α, -conj σ)` is a unitary matrix for every turn. It maps the pairs of a
periodic real function `k` and a function `f` with `exp (π i t) * f t` real onto the pairs of the
opposite kind. On `(p, q)` it sends the pair `(exp (π i t) * f, 0)` to `(f, 0)`, so it undoes the
cut.
-/

@[expose] public section

open MeasureTheory Set
open scoped ClosedSubmodule ComplexConjugate ContDiff

namespace CftAnyons

/-! ### The multipliers -/

/-- The functions `κ = cos α`, `σ t = exp (-π i t) * sin (α t)` and `τ = conj σ`. -/
private theorem exists_multipliers {p q : ℝ} (hpq : p < q) (hq : q < p + 1) :
    ∃ κ σ τ : C(AddCircle (1 : ℝ), ℂ), (ContDiff ℝ 2 fun t : ℝ ↦ κ t) ∧
      (ContDiff ℝ 2 fun t : ℝ ↦ σ t) ∧ (ContDiff ℝ 2 fun t : ℝ ↦ τ t) ∧
      (∀ t, conj (κ t) = κ t) ∧ (∀ t, conj (σ t) = τ t) ∧
      (∀ t, τ t = fourier (1 : ℤ) t * σ t) ∧ κ * κ + σ * τ = 1 ∧
      ∀ t ∈ Ioo p q, κ t = 0 ∧ σ t * Complex.exp (Real.pi * t * Complex.I) = 1 := by
  obtain ⟨β, hβ, hper, hβ₁⟩ := exists_contDiff_antiperiodic_plateau hpq.le hq
  let α (t : ℝ) : ℝ := Real.pi / 2 * β t
  have hα : ContDiff ℝ 2 α := (contDiff_const.mul hβ).of_le (by simp)
  have hα' (t : ℝ) : α (t + 1) = -α t := by simp only [α, hper t, mul_neg]
  have he (s : ℝ) : ContDiff ℝ 2 fun t : ℝ ↦ Complex.exp (s * t * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  have hs : ContDiff ℝ 2 fun t : ℝ ↦ (Real.sin (α t) : ℂ) := Complex.ofRealCLM.contDiff.comp hα.sin
  have hκ : ContDiff ℝ 2 fun t : ℝ ↦ (Real.cos (α t) : ℂ) := Complex.ofRealCLM.contDiff.comp hα.cos
  have hσ := (he (-Real.pi)).mul hs
  have hτ := (he Real.pi).mul hs
  have hκp : Function.Periodic (fun t : ℝ ↦ (Real.cos (α t) : ℂ)) 1 := fun t ↦ by
    simp only [hα', Real.cos_neg]
  have hσp : Function.Periodic
      (fun t : ℝ ↦ Complex.exp ((-Real.pi : ℝ) * t * Complex.I) * (Real.sin (α t) : ℂ)) 1 :=
    fun t ↦ by
      have h : ((-Real.pi : ℝ) * (t + 1 : ℝ) * Complex.I : ℂ) =
          (-Real.pi : ℝ) * t * Complex.I - Real.pi * Complex.I := by push_cast; ring
      simp only [hα', Real.sin_neg]
      rw [h, Complex.exp_sub_pi_mul_I, Complex.ofReal_neg (Real.sin _), neg_mul_neg]
  have hτp : Function.Periodic
      (fun t : ℝ ↦ Complex.exp (Real.pi * t * Complex.I) * (Real.sin (α t) : ℂ)) 1 :=
    fun t ↦ by
      have h : (Real.pi * (t + 1 : ℝ) * Complex.I : ℂ) =
          Real.pi * t * Complex.I + Real.pi * Complex.I := by push_cast; ring
      simp only [hα', Real.sin_neg]
      rw [h, Complex.exp_add_pi_mul_I, Complex.ofReal_neg, neg_mul_neg]
  refine ⟨⟨hκp.lift, hκ.continuous.quotient_lift _⟩, ⟨hσp.lift, hσ.continuous.quotient_lift _⟩,
    ⟨hτp.lift, hτ.continuous.quotient_lift _⟩, hκ, hσ, hτ, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    ContinuousMap.ext fun t ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · induction t using QuotientAddGroup.induction_on with | H t
    exact Complex.conj_ofReal _
  · induction t using QuotientAddGroup.induction_on with | H t
    change conj (Complex.exp _ * _) = Complex.exp _ * _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  · induction t using QuotientAddGroup.induction_on with | H t
    change Complex.exp _ * _ = fourier (1 : ℤ) (t : AddCircle (1 : ℝ)) * (Complex.exp _ * _)
    rw [fourier_coe_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · induction t using QuotientAddGroup.induction_on with | H t
    change (Real.cos (α t) : ℂ) * Real.cos (α t) + Complex.exp _ * (Real.sin (α t) : ℂ) *
      (Complex.exp _ * (Real.sin (α t) : ℂ)) = 1
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    have h : ((-Real.pi : ℝ) * t * Complex.I + Real.pi * t * Complex.I : ℂ) = 0 := by
      push_cast; ring
    rw [h, Complex.exp_zero, one_mul]
    exact_mod_cast by simpa [sq] using Real.cos_sq_add_sin_sq (α t)
  · change (Real.cos (α t) : ℂ) = 0
    simp only [α, hβ₁ t ⟨ht.1.le, ht.2.le⟩, mul_one, Real.cos_pi_div_two, Complex.ofReal_zero]
  · change Complex.exp _ * (Real.sin (α t) : ℂ) * _ = 1
    simp only [α, hβ₁ t ⟨ht.1.le, ht.2.le⟩, mul_one, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [← Complex.exp_add]
    simp

/-! ### The rotation of pairs of functions -/

/-- The unitary matrix with the rows `(A, C)` and `(C, -A')`, where `A'` is the adjoint of `A` and
`C` is self-adjoint, and `C ^ 2 + A' * A = 1`. -/
private theorem rotation_rules {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A A' C : E →ₗ[ℂ] E} (hA : ∀ f g, inner ℂ (A f) g = inner ℂ f (A' g))
    (hA' : ∀ f g, inner ℂ (A' f) g = inner ℂ f (A g))
    (hC : ∀ f g, inner ℂ (C f) g = inner ℂ f (C g)) (hAC : ∀ f, A (C f) = C (A f))
    (hAC' : ∀ f, A' (C f) = C (A' f)) (hAA : ∀ f, A (A' f) = A' (A f))
    (h1 : ∀ f, C (C f) + A (A' f) = f) :
    (∀ f g, A (A' f + C g) + C (C f - A g) = f) ∧ (∀ f g, C (A' f + C g) - A' (C f - A g) = g) ∧
      ∀ f g, ‖A f + C g‖ ^ 2 + ‖C f - A' g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  refine ⟨fun f g ↦ ?_, fun f g ↦ ?_, fun f g ↦ ?_⟩
  · rw [map_add, map_sub, hAC]
    linear_combination (norm := module) h1 f
  · rw [map_add, map_sub, hAC', ← hAA]
    linear_combination (norm := module) h1 g
  · obtain ⟨u, hu⟩ : ∃ u, u = A f + C g := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = C f - A' g := ⟨_, rfl⟩
    have h₁ : A' u + C v = f := by
      rw [hu, hv, map_add, map_sub, hAC', ← hAA]
      linear_combination (norm := module) h1 f
    have h₂ : C u - A v = g := by
      rw [hu, hv, map_add, map_sub, hAC]
      linear_combination (norm := module) h1 g
    have h : inner ℂ u u + inner ℂ v v = inner ℂ f f + inner ℂ g g := by
      calc inner ℂ u u + inner ℂ v v
          = inner ℂ (A f + C g) u + inner ℂ (C f - A' g) v := by rw [← hu, ← hv]
        _ = inner ℂ f (A' u + C v) + inner ℂ g (C u - A v) := by
            rw [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, hA, hC, hC, hA']
            ring
        _ = inner ℂ f f + inner ℂ g g := by rw [h₁, h₂]
    rw [← hu, ← hv]
    simp only [inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h

/-- Real-linear maps `ι` and `ρ` from vectors to functions with maps `p` and `q` back turn a
rotation of the pairs of functions into a rotation of the pairs of vectors. The kernel of `ρ` is
spanned by `w`, and `φ` is the coordinate of `w`. -/
private theorem exists_rotation_of_maps {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A A' C : E →ₗ[ℝ] E}
    (hinv₁ : ∀ f g, A (A' f + C g) + C (C f - A g) = f)
    (hinv₂ : ∀ f g, C (A' f + C g) - A' (C f - A g) = g)
    (hnorm : ∀ f g, ‖A f + C g‖ ^ 2 + ‖C f - A' g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2)
    {ι ρ : V →ₗ[ℝ] E} {p q : E →ₗ[ℝ] V} {φ : V →ₗ[ℝ] ℝ} {w : V} (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (hp : ∀ x, p (ι x) = x) (hρ : ∀ y, ‖y‖ ^ 2 = ‖ρ y‖ ^ 2 + φ y ^ 2)
    (hq : ∀ y, q (ρ y) + φ y • w = y) (hρw : ρ w = 0) (hφw : φ w = 1)
    (h₁ : ∀ y x, ι (p (A (ρ y) + C (ι x))) = A (ρ y) + C (ι x))
    (h₂ : ∀ y x, ρ (q (C (ρ y) - A' (ι x))) = C (ρ y) - A' (ι x) ∧
      φ (q (C (ρ y) - A' (ι x))) = 0)
    (h₃ : ∀ u v, ι (p (C (ι u) - A (ρ v))) = C (ι u) - A (ρ v))
    (h₄ : ∀ u v, ρ (q (A' (ι u) + C (ρ v))) = A' (ι u) + C (ρ v) ∧
      φ (q (A' (ι u) + C (ρ v))) = 0) :
    ∃ Q : WithLp 2 (V × V) ≃ₗᵢ[ℝ] WithLp 2 (V × V), ∀ y x,
      Q (.toLp 2 (y, x)) =
        .toLp 2 (p (A (ρ y) + C (ι x)), q (C (ρ y) - A' (ι x)) + φ y • w) := by
  let T : WithLp 2 (V × V) →ₗ[ℝ] WithLp 2 (V × V) :=
    (WithLp.linearEquiv 2 ℝ (V × V)).symm.toLinearMap ∘ₗ
      ((p ∘ₗ (A ∘ₗ ρ ∘ₗ .fst ℝ V V + C ∘ₗ ι ∘ₗ .snd ℝ V V)).prod
        (q ∘ₗ (C ∘ₗ ρ ∘ₗ .fst ℝ V V - A' ∘ₗ ι ∘ₗ .snd ℝ V V) +
          (φ ∘ₗ .fst ℝ V V).smulRight w)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (V × V)).toLinearMap
  have hT (y x : V) : T (.toLp 2 (y, x)) =
      .toLp 2 (p (A (ρ y) + C (ι x)), q (C (ρ y) - A' (ι x)) + φ y • w) := rfl
  have hiso (z) : ‖T z‖ = ‖z‖ := by
    obtain ⟨y, x⟩ := z
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hT, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p _‖ ^ 2 + ‖q _ + φ y • w‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2
    rw [← hι (p _), h₁, hρ (q _ + φ y • w), map_add, map_add, (h₂ y x).1, (h₂ y x).2, map_smul,
      map_smul, hρw, hφw, smul_zero, add_zero, smul_eq_mul, mul_one, zero_add, ← add_assoc, hnorm,
      hρ y, hι]
    ring
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨T, hiso⟩ fun z ↦ ?_, hT⟩
  obtain ⟨u, v⟩ := z
  refine ⟨.toLp 2 (q (A' (ι u) + C (ρ v)) + φ v • w, p (C (ι u) - A (ρ v))), ?_⟩
  change T _ = _
  rw [hT, map_add ρ, map_add φ, (h₄ u v).1, (h₄ u v).2, map_smul, map_smul, hρw, hφw, h₃, smul_zero,
    add_zero, smul_eq_mul, mul_one, zero_add, hinv₁, hinv₂, hp, hq]

/-! ### The rotation of pairs of vectors -/

/-- The rotation maps `(y, 0)` to `(x, 0)` if `y` is the vector of the cut at `a` of a vector `x`
that is localised over the turns from `p` to `q`, and it has a Hilbert–Schmidt antilinear part.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem exists_ramond_rotation {a p q : ℝ} (hap : a ≤ p) (hpq : p < q) (hqa : q ≤ a + 1)
    (hq : q < p + 1) :
    ∃ Q : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ]
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ x ∈ majoranaSpace (circleTurnPoint '' Ioo p q), ∀ y, IsRamondCut a x y →
        Q (.toLp 2 (y, 0)) = .toLp 2 (x, 0)) ∧
      ∃ d : HilbertBasis (ℕ ⊕ ℕ) ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖Q (d k) + Complex.I • Q (Complex.I • d k)‖ ^ 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨κ, σ, τ, hκ, hσ, hτ, hκc, hσc, hτσ, h1, hval⟩ := exists_multipliers hpq hq
  obtain ⟨M, hM, hone, hmul, hadd, hadj⟩ :=
    ContinuousMap.exists_mul_Lp (volume : Measure (AddCircle (1 : ℝ)))
  obtain ⟨ι, P, hι, hι', hιn, hP⟩ := exists_majorana_maps
  obtain ⟨φ, ρ, R, hφ, hρ, hρ', hρn, hR⟩ := exists_ramond_maps
  have hτc (t) : conj (τ t) = σ t := by rw [← hσc, Complex.conj_conj]
  have hcomm (m m') (f) : M m (M m' f) = M m' (M m f) := by rw [← hmul, mul_comm, hmul]
  obtain ⟨r₁, r₂, r₃⟩ := rotation_rules (A := M σ) (A' := M τ) (C := M κ)
    (fun f g ↦ hadj _ _ f g hσc) (fun f g ↦ hadj _ _ f g hτc) (fun f g ↦ hadj _ _ f g hκc)
    (hcomm _ _) (hcomm _ _) (hcomm _ _) fun f ↦ by rw [← hmul, ← hmul, ← hadd, h1, hone]
  -- The vectors of the four kinds of products.
  have eσ (y) : IsMajoranaVector (M σ (ρ y)) (P (M σ (ρ y))) := hP _ <| by
    filter_upwards [hM σ (ρ y), (hρ y).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, hσc, hτσ, mul_assoc]
  have eκ (x) : IsMajoranaVector (M κ (ι x)) (P (M κ (ι x))) := hP _ <| by
    filter_upwards [hM κ (ι x), (hι x).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, hκc, mul_left_comm]
  have eκ' (y) : IsRamondVector (M κ (ρ y)) (R (M κ (ρ y))) := hR _ <| by
    filter_upwards [hM κ (ρ y), (hρ y).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, hκc]
  have eτ (x) : IsRamondVector (M τ (ι x)) (R (M τ (ι x))) := hR _ <| by
    filter_upwards [hM τ (ι x), (hι x).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, hτc, hτσ]
    ring
  have hφ₀ {k : TurnL2} {y} (h : IsRamondVector k y) : φ y = 0 :=
    (hφ y).trans (exists_isRamondVector.2.2.1 k y h)
  have hφw : φ (Complex.I • ell2Basis ℕ 0) = 1 := by
    rw [hφ, ell2Basis_apply]
    simp
  have hρw : ρ (Complex.I • ell2Basis ℕ 0) = 0 := by
    have h := hρ (Complex.I • ell2Basis ℕ 0)
    rw [hφw, one_smul, sub_self] at h
    rw [← (hρ' _ _ h).1, map_zero]
  obtain ⟨Q, hQ⟩ := exists_rotation_of_maps (A := (M σ).restrictScalars ℝ)
    (A' := (M τ).restrictScalars ℝ) (C := (M κ).restrictScalars ℝ) r₁ r₂ r₃ (ι := ι) (ρ := ρ)
    (p := P) (q := R) (φ := φ) (w := Complex.I • ell2Basis ℕ 0) hιn (fun x ↦ (hι' _ _ (hι x)).2)
    hρn (fun y ↦ by rw [(hρ' _ _ (hρ y)).2, sub_add_cancel]) hρw hφw
    (fun y x ↦ by
      rw [map_add P, map_add ι]
      exact congrArg₂ _ (hι' _ _ (eσ y)).1 (hι' _ _ (eκ x)).1)
    (fun y x ↦ by
      rw [map_sub R, map_sub ρ, map_sub φ]
      exact ⟨congrArg₂ _ (hρ' _ _ (eκ' y)).1 (hρ' _ _ (eτ x)).1,
        (congrArg₂ _ (hφ₀ (eκ' y)) (hφ₀ (eτ x))).trans (sub_zero 0)⟩)
    (fun x y ↦ by
      rw [map_sub P, map_sub ι]
      exact congrArg₂ _ (hι' _ _ (eκ x)).1 (hι' _ _ (eσ y)).1)
    (fun x y ↦ by
      rw [map_add R, map_add ρ, map_add φ]
      exact ⟨congrArg₂ _ (hρ' _ _ (eτ x)).1 (hρ' _ _ (eκ' y)).1,
        (congrArg₂ _ (hφ₀ (eτ x)) (hφ₀ (eκ' y))).trans (add_zero 0)⟩)
  have hQl (y) (hy : φ y = 0) :
      Q (.toLp 2 (y, 0)) = .toLp 2 (P (M σ (ρ y)), R (M κ (ρ y))) := by
    rw [hQ, hy]
    simp
  have hQr (x) : Q (.toLp 2 (0, x)) = .toLp 2 (P (M κ (ι x)), -R (M τ (ι x))) := by
    rw [hQ]
    simp
  refine ⟨Q, fun x hx y hxy ↦ ?_, ?_⟩
  · obtain ⟨f, k, hf, hk, hfk⟩ := hxy
    obtain ⟨f', hsupp, hf'⟩ := mem_majoranaSpace.mp hx
    obtain rfl : f' = f := (hι' _ _ hf').1.symm.trans (hι' _ _ hf).1
    rw [AddCircle.ae_iff_ae_mem_Ioo a] at hsupp
    have hoff {t : ℝ} (ht : t ∈ Ioo a (a + 1)) (ht' : t ∉ Ioo p q) :
        circleTurnPoint_periodic.lift (t : AddCircle (1 : ℝ)) ∉ circleTurnPoint '' Ioo p q := by
      rintro ⟨s, hs, hst⟩
      obtain rfl : s = t := circleTurnPoint_injOn_Ico a
        ⟨hap.trans hs.1.le, hs.2.trans_le hqa⟩ (Ioo_subset_Ico_self ht) hst
      exact ht' hs
    have h₁ : M σ k = f' := Lp.ext <| (AddCircle.ae_iff_ae_mem_Ioo a).mpr <| by
      filter_upwards [(AddCircle.ae_iff_ae_mem_Ioo a).mp (hM σ k), hfk, hsupp] with t h₁ h₂ h₃ ht
      rw [h₁ ht, h₂ ht]
      by_cases ht' : t ∈ Ioo p q
      · rw [← mul_assoc, (hval t ht').2, one_mul]
      · rw [h₃ ht (hoff ht ht'), mul_zero, mul_zero]
    have h₂ : M κ k = 0 := Lp.ext <| (AddCircle.ae_iff_ae_mem_Ioo a).mpr <| by
      filter_upwards [(AddCircle.ae_iff_ae_mem_Ioo a).mp (hM κ k), hfk, hsupp,
        (AddCircle.ae_iff_ae_mem_Ioo a).mp 
          (Lp.coeFn_zero ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))] with t h₁ h₂ h₃ h₄ ht
      rw [h₁ ht, h₂ ht, h₄ ht, Pi.zero_apply]
      by_cases ht' : t ∈ Ioo p q
      · rw [(hval t ht').1, zero_mul]
      · rw [h₃ ht (hoff ht ht'), mul_zero, mul_zero]
    rw [hQl y (hφ₀ hk), (hρ' _ _ hk).1, h₁, h₂, (hι' _ _ hf).2, map_zero]
  · obtain ⟨d, hd, hd'⟩ := (ell2Basis ℕ).exists_prod (ell2Basis ℕ)
    have hId (n : ℕ) : Complex.I • d (.inl n) = .toLp 2 (Complex.I • ell2Basis ℕ n, 0) :=
      (congrArg _ (hd n)).trans (congrArg (WithLp.toLp 2) (Prod.ext rfl (smul_zero _)))
    have hId' (n : ℕ) : Complex.I • d (.inr n) = .toLp 2 (0, Complex.I • ell2Basis ℕ n) :=
      (congrArg _ (hd' n)).trans (congrArg (WithLp.toLp 2) (Prod.ext (smul_zero _) rfl))
    have hsq (u v u' v' : lp (fun _ : ℕ ↦ ℂ) 2) :
        ‖WithLp.toLp 2 (u, v) + Complex.I • WithLp.toLp 2 (u', v')‖ ^ 2 =
          ‖u + Complex.I • u'‖ ^ 2 + ‖v + Complex.I • v'‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hφn (n : ℕ) : φ (ell2Basis ℕ (n + 1)) = 0 ∧
        φ (Complex.I • ell2Basis ℕ (n + 1)) = 0 := by
      have h : ell2Basis ℕ (n + 1) 0 = 0 := by
        rw [ell2Basis_apply, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n).symm]
      rw [hφ, hφ, lp.coeFn_smul, Pi.smul_apply, h, smul_zero]
      exact ⟨rfl, rfl⟩
    have hρb (n : ℕ) : ∀ᵐ t, ρ (ell2Basis ℕ (n + 1)) t -
        Complex.I * ρ (Complex.I • ell2Basis ℕ (n + 1)) t = √2 * fourier (-n - 1 : ℤ) t := by
      have h := hρ (ell2Basis ℕ (n + 1))
      have h' := hρ (Complex.I • ell2Basis ℕ (n + 1))
      rw [(hφn n).1, zero_smul, sub_zero] at h
      rw [(hφn n).2, zero_smul, sub_zero] at h'
      exact h.ae_sub_I_mul h'
    have hιb (n : ℕ) : ∀ᵐ t, ι (ell2Basis ℕ n) t - Complex.I * ι (Complex.I • ell2Basis ℕ n) t =
        √2 * fourier (-n - 1 : ℤ) t := (hι _).ae_sub_I_mul (hι _)
    refine ⟨d, Summable.sum _ ((summable_nat_add_iff 1).mp ?_) ?_⟩
    · refine ((summable_antilinear_of_mul hσ hρb (fun n ↦ hM σ _) (fun n ↦ hM σ _)
        fun n j ↦ (eσ _).norm_add_I_smul_apply_le (eσ _) j).add
          (summable_antilinear_of_mul hκ hρb (fun n ↦ hM κ _) (fun n ↦ hM κ _)
            fun n j ↦ (eκ' _).norm_add_I_smul_apply_le (eκ' _) j)).congr fun n ↦ ?_
      rw [Function.comp_apply, hId, hd, hQl _ (hφn n).1, hQl _ (hφn n).2, hsq]
    · refine ((summable_antilinear_of_mul hκ hιb (fun n ↦ hM κ _) (fun n ↦ hM κ _)
        fun n j ↦ (eκ _).norm_add_I_smul_apply_le (eκ _) j).add
          (summable_antilinear_of_mul hτ hιb (fun n ↦ hM τ _) (fun n ↦ hM τ _)
            fun n j ↦ (eτ _).norm_add_I_smul_apply_le (eτ _) j)).congr fun n ↦ ?_
      rw [Function.comp_apply, hId', hd', hQr, hQr, hsq, smul_neg, ← neg_add, norm_neg]

end CftAnyons
