/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.ComplexLinearOfReal
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.ImplementerContinuity
import CftAnyons.Results.Fermion.ShaleStinespring
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.SpinorDiffeos

/-!
# Local implementers of the circle diffeomorphisms for the even part of the real free fermion

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, `j` an even part and `A` a net on the circle whose
algebra of an arc `I` is the even algebra of the one-particle vectors that are localised in `I`. The
circle diffeomorphisms act on the one-particle space by real-linear isometries `R g`, up to signs
(`CftAnyons.exists_spinor_circleDiffeo`), and `R g` has a unitary implementer `W g` on the Fock
space.

* Interpolation between the lifts of `1` and `g` joins `R 1`, which is a sign, to `R g`. So `W g`
  restricts to a unitary `U g` of the even part.
* A sign of `R g` is implemented by a parity, which is the identity on the even part. So the signs
  do not matter for `U g`: it is multiplicative up to a phase, continuous up to phases along smooth
  families, and it commutes with the algebra of the complementary arc if `g` is localised in an arc.
  By Haag duality it then lies in the algebra of the arc.
* If `g` is a Möbius map, `R g` is complex linear. So it has a second quantisation, which fixes the
  vacuum, and `W g` is a phase times this second quantisation. This ties `U g` to the Möbius
  representation of the net, if that is known to come from second quantisations.

`module: majorana-implementers`
-/

@[expose] public section

open Filter Set Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

/-- Every diffeomorphism of the circle is joined to the identity by a smooth family, the
interpolation of the lifts. -/
private theorem exists_smooth_path (g : circleDiffeoGroup) :
    ∃ (F : (Fin 1 → ℝ) → ℝ → ℝ) (h : Icc (0 : Fin 1 → ℝ) 1 → circleDiffeoGroup),
      (∀ s ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ t : ℝ,
        ContDiffAt ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ F p.1 p.2) (s, t)) ∧
      (∀ s t, (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) ∧
      (∃ s, h s = 1) ∧ ∃ s, h s = g := by
  obtain ⟨φ, hφ⟩ := exists_diffeoLift g
  let F (s : Fin 1 → ℝ) (t : ℝ) : ℝ := (1 - s 0) * t + s 0 * φ.val t
  have hd (s : Fin 1 → ℝ) (t : ℝ) : HasDerivAt (F s) ((1 - s 0) + s 0 * deriv φ.val t) t :=
    (((hasDerivAt_id t).const_mul (1 - s 0)).add ((φ.hasDerivAt t).const_mul (s 0))).congr_deriv
      (by simp)
  have hex (s : Icc (0 : Fin 1 → ℝ) 1) :
      ∃ h : circleDiffeoGroup, ∀ t, h.val (circleTurnPoint t) = circleTurnPoint (F s t) := by
    refine exists_circleDiffeo_of_deriv_pos
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul φ.contDiff)) (fun t ↦ ?_)
      fun t ↦ ?_
    · simp only [F, φ.add_one]
      ring
    · have h₀ : 0 ≤ s.val 0 := s.2.1 0
      have h₁ : s.val 0 ≤ 1 := s.2.2 0
      rw [(hd s t).deriv]
      obtain h | h := h₀.eq_or_lt
      · simp [← h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₁) (mul_pos h (φ.deriv_pos t))
  choose h hh using hex
  have hext {g g' : circleDiffeoGroup}
      (H : ∀ t, g.val (circleTurnPoint t) = g'.val (circleTurnPoint t)) : g = g' :=
    Subtype.ext (Homeomorph.ext (circleTurnPoint_surjective.forall.mpr H))
  refine ⟨F, h, fun s _ t ↦ ContDiff.contDiffAt ?_, hh,
    ⟨⟨0, by simp⟩, hext fun t ↦ by simp [hh, F]⟩, ⟨⟨1, by simp⟩, hext fun t ↦ by simp [hh, hφ, F]⟩⟩
  have hs : ContDiff ℝ ∞ fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0 := by fun_prop
  exact ((contDiff_const.sub hs).mul contDiff_snd).add (hs.mul (φ.contDiff.comp contDiff_snd))

section

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- A sign is implemented by a unitary that is the identity on the even part. -/
private theorem exists_implementer_sign (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) (σ : ℤˣ) :
    ∃ P : F ≃ₗᵢ[ℂ] F, (∀ f x, P (c f x) = c (σ • f) (P x)) ∧ ∀ x, P (j x) = j x := by
  obtain rfl | rfl := Int.units_eq_one_or σ
  · exact ⟨.refl ℂ F, by simp, by simp⟩
  obtain ⟨P, hP, hPP, hPΩ, hPc⟩ := hc.exists_parity
  refine ⟨Unitary.linearIsometryEquiv ⟨P, Unitary.mem_iff.mpr (by simp [hP.star_eq, hPP])⟩,
    fun f x ↦ ?_, fun x ↦ (hc.mem_range_iff hj hPΩ hPc (j x)).1.mp ⟨x, rfl⟩⟩
  change P (c f x) = c ((-1 : ℤˣ) • f) (P x)
  simpa using DFunLike.congr_fun (hPc f) x

/-- A real-linear isometry times a sign. -/
private theorem exists_sign_smul (σ : ℤˣ) (R : h ≃ₗᵢ[ℝ] h) :
    ∃ T : h ≃ₗᵢ[ℝ] h, ∀ x, T x = σ • R x := by
  obtain rfl | rfl := Int.units_eq_one_or σ
  · exact ⟨R, by simp⟩
  · exact ⟨R.trans (.neg ℝ), by simp⟩

/-- If `W` implements a map that is a sign on `V`, its restriction to the even part commutes with
the even algebra of `V`. -/
private theorem mem_commutant_of_sign (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {R : h → h}
    {W : F ≃ₗᵢ[ℂ] F} (hW : ∀ f x, W (c f x) = c (R f) (W x)) {U : H ≃ₗᵢ[ℂ] H}
    (hU : ∀ x, j (U x) = W (j x)) {V : Set h} {σ : ℤˣ} (hσ : ∀ x ∈ V, R x = σ • x) :
    (U : H →L[ℂ] H) ∈ (evenAlgebra c j V).commutant := by
  have hinv := hj.apply_mem_range hc
  refine (mem_evenAlgebra_commutant_iff hc hinv V _).mpr fun f hf g hg x ↦ ?_
  change c f (c g (j (U x))) = j (U _)
  rw [hU, hU, apply_adjoint_generator hinv, hW, hW, hσ f hf, hσ g hg]
  obtain rfl | rfl := Int.units_eq_one_or σ <;> simp

/-- If `W₁` and `W₂` implement maps that differ by a sign, their restrictions to the even part
differ by a phase. -/
private theorem exists_phase_of_sign (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {R₁ R₂ : h → h}
    {W₁ W₂ : F ≃ₗᵢ[ℂ] F} (hW₁ : ∀ f x, W₁ (c f x) = c (R₁ f) (W₁ x))
    (hW₂ : ∀ f x, W₂ (c f x) = c (R₂ f) (W₂ x)) {σ : ℤˣ} (hσ : ∀ x, R₁ x = σ • R₂ x)
    {U₁ U₂ : H ≃ₗᵢ[ℂ] H} (hU₁ : ∀ x, j (U₁ x) = W₁ (j x)) (hU₂ : ∀ x, j (U₂ x) = W₂ (j x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, U₁ x = z • U₂ x := by
  obtain ⟨P, hP, hPj⟩ := exists_implementer_sign hc hj σ
  obtain ⟨z, hz, h⟩ := hc.exists_eq_smul_of_implements (R := R₁) (U := W₂.trans P) (V := W₁)
    (fun f x ↦ by simp [hW₂, hP, hσ]) hW₁
  exact ⟨z, hz, fun x ↦ j.injective (by simp [hU₁, h, ← hU₂, hPj])⟩

/-- Let `W s` implement `R s`, let `σ s • R s` be continuous, and let the antilinear parts of the
relative isometries tend to zero. Then the restrictions of `W s` to the even part have continuous
transition probabilities. -/
private theorem continuous_norm_inner_of_sign (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {X ι : Type*} [TopologicalSpace X] {R : X → h ≃ₗᵢ[ℝ] h} {W : X → F ≃ₗᵢ[ℂ] F}
    (hW : ∀ s f x, W s (c f x) = c (R s f) (W s x)) {U : X → H ≃ₗᵢ[ℂ] H}
    (hU : ∀ s x, j (U s x) = W s (j x)) {σ : X → ℤˣ} (hσ : ∀ x, Continuous fun s ↦ σ s • R s x)
    (e : HilbertBasis ι ℂ h)
    (hd : ∀ s₀, Tendsto (fun s ↦ ∑' i, ‖(R s₀).symm (R s (e i)) +
      Complex.I • (R s₀).symm (R s (Complex.I • e i))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0)) (ξ η : H) :
    Continuous fun s ↦ ‖inner ℂ η (U s ξ)‖ := by
  choose P hP hPj using exists_implementer_sign hc hj
  choose T hT using fun s ↦ exists_sign_smul (σ s) (R s)
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  have hsymm (x : h) : (T s₀).symm x = σ s₀ • (R s₀).symm x := by
    refine (T s₀).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, hT]
    obtain h | h := Int.units_eq_one_or (σ s₀) <;> simp [h]
  have hcont := hc.continuousAt_norm_inner (c₂ := c) T (fun s ↦ (W s).trans (P (σ s)))
    (fun s f x ↦ by simp [hW, hP, hT]) s₀ (fun f ↦ by simpa only [hT] using (hσ f).continuousAt) e
    ((hd s₀).congr fun s ↦ tsum_congr fun i ↦ ?_) (j ξ) (j η)
  · simpa [← hU, hPj] using hcont
  · simp only [hsymm, hT]
    obtain h | h := Int.units_eq_one_or (σ s₀) <;> obtain h' | h' := Int.units_eq_one_or (σ s) <;>
      simp [h, h', ← neg_add, -neg_add_rev]

/-- An implementer of a complex-linear isometry is a phase times its second quantisation. -/
private theorem exists_secondQuantisation [CompleteSpace h] (hc : IsFockRep c Ω) {R : h ≃ₗᵢ[ℝ] h}
    (hR : ∀ x, R (Complex.I • x) = Complex.I • R x) {W : F ≃ₗᵢ[ℂ] F}
    (hW : ∀ f x, W (c f x) = c (R f) (W x)) :
    ∃ (r : h →L[ℂ] h) (Γ : F →L[ℂ] F) (z : ℂ), (∀ x, r x = R x) ∧ Γ Ω = Ω ∧
      (∀ f, Γ * c f = c (r f) * Γ) ∧ ‖z‖ = 1 ∧ ∀ x, W x = z • Γ x := by
  let T : h ≃ₗᵢ[ℂ] h :=
    { R with
      map_smul' := fun a x ↦ R.toLinearEquiv.toLinearMap.map_complex_smul_of_map_I_smul (hR x) a }
  obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{_, _, 0} hc
  let u := Unitary.linearIsometryEquiv.symm T
  obtain ⟨z, hz, h⟩ := hc.exists_eq_smul_of_implements (U := Unitary.linearIsometryEquiv (Γ u))
    (fun f x ↦ DFunLike.congr_fun ((hΓ u).2 f) x) hW
  exact ⟨u, Γ u, z, fun _ ↦ rfl, (hΓ u).1, (hΓ u).2, hz, h⟩

end

/-- **The even part of the real free fermion is covariant under the diffeomorphisms of the circle**:
if the algebras of a net are the even algebras of the arcs, the diffeomorphisms have projective
local implementers `U g`, which are projectively continuous. If `g` is a Möbius map `m`, then `U g`
is a phase times the restriction of an operator `W` on the Fock space that fixes the vacuum and is
the second quantisation of a complex-linear map `r` which moves the localisation as `m` does. Such
`r` and `W` exist for every Möbius map. For the net of `module: majorana-even-net.net` the Möbius
representation has the same form, and `module: majorana-diffeo-covariance.covariant` concludes that
it agrees with `U` up to phases. `module: majorana-implementers.exists` -/
theorem exists_implementers_of_algebras_eq {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
      LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
      ∀ (g : circleDiffeoGroup) (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ),
        (∀ p, g.val p = m • p) →
          ∃ (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F) (z : ℂ),
            (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
              r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) ∧
            W Ω = Ω ∧ (∀ f, W * c f = c (r f) * W) ∧ ‖z‖ = 1 ∧
            ∀ x, j ((U g : H →L[ℂ] H) x) = z • W (j x) := by
  obtain ⟨R, hRmem, hRmul, hRloc, hRsum, hRfam, hRmob⟩ := exists_spinor_circleDiffeo
  let e := ell2Basis ℕ
  -- the isometry of the identity is a sign, so its antilinear part vanishes
  have hR₁ : ∑' i, ‖R 1 (e i) + Complex.I • R 1 (Complex.I • e i)‖ₑ ^ 2 < 4 := by
    obtain ⟨σ, hσ⟩ := hRmul 1 1
    have h₁ (x : lp (fun _ : ℕ ↦ ℂ) 2) : R 1 x = σ • x := by
      obtain ⟨y, rfl⟩ := (R 1).surjective x
      simpa using hσ y
    have h₀ (x : lp (fun _ : ℕ ↦ ℂ) 2) : R 1 x + Complex.I • R 1 (Complex.I • x) = 0 := by
      rw [h₁, h₁, smul_comm Complex.I σ, ← smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
        add_neg_cancel, smul_zero]
    simp [h₀]
  choose W hW using fun g ↦ hc.exists_implementer hc (R g) e (hRsum g ℕ e)
  have hV (g : circleDiffeoGroup) : ∃ V : H ≃ₗᵢ[ℂ] H, ∀ x, j (V x) = W g (j x) := by
    obtain ⟨Φ, h, hΦ, hh, ⟨s₀, hs₀⟩, s₁, rfl⟩ := exists_smooth_path g
    have : PreconnectedSpace (Icc (0 : Fin 1 → ℝ) 1) :=
      Subtype.preconnectedSpace (convex_Icc _ _).isPreconnected
    exact hc.even_of_preconnected hc hj hj (fun s ↦ R (h s)) e
      ((hRfam 1 _ Φ h hΦ hh).2 ℕ e) (s₁ := s₀) (by rw [hs₀]; exact hR₁) s₁ _ (hW _)
  choose V hV using hV
  refine ⟨fun g ↦ Unitary.linearIsometryEquiv.symm (V g), ⟨fun g I ↦ ?_, fun g I hI ↦ ?_,
    fun g g' ↦ ?_⟩, fun n S Φ h hΦ hh ξ η ↦ ?_, fun g m hm ↦ ?_⟩
  · -- (D1) covariance
    have himage : R g '' (majoranaSpace (I : Set (OnePoint ℝ)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
        majoranaSpace (I.map g.val : Set (OnePoint ℝ)) := by
      ext y
      obtain ⟨x, rfl⟩ := (R g).surjective y
      rw [(R g).injective.mem_set_image]
      exact (hRmem g I x).symm
    rw [hA, hA]
    refine (image_congr fun a _ ↦ ?_).trans ((image_evenAlgebra (W g) (hW g) (V g) (hV g) _).trans
      (congrArg (fun S ↦ (evenAlgebra c j S : Set (H →L[ℂ] H))) himage))
    change (V g : H →L[ℂ] H) * a * ContinuousLinearMap.adjoint (V g : H →L[ℂ] H) = _
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    rfl
  · -- (D2) locality, by Haag duality for the complementary arc
    obtain ⟨σ, hσ⟩ := hRloc g I hI
    have hmem := mem_commutant_of_sign hc hj (hW g) (hV g) hσ
    rw [← hA, ← isHaagDual_of_algebras_eq hc hj hA I.compl, ProperArc.compl_compl] at hmem
    exact hmem
  · -- (D3) products
    obtain ⟨σ, hσ⟩ := hRmul g g'
    obtain ⟨z, hz, h⟩ := exists_phase_of_sign hc hj (R₁ := fun x ↦ R g (R g' x))
      (W₁ := (W g').trans (W g)) (fun f x ↦ (congrArg (W g) (hW g' f x)).trans (hW g _ _))
      (hW (g * g')) hσ
      (U₁ := (V g').trans (V g)) (fun x ↦ by simp [hV]) (hV (g * g'))
    exact ⟨z, hz, ContinuousLinearMap.ext h⟩
  · -- (D0) continuity
    obtain ⟨⟨σ, hσ⟩, hd⟩ := hRfam n S Φ h hΦ hh
    exact continuous_norm_inner_of_sign hc hj (fun s ↦ hW (h s)) (fun s ↦ hV (h s)) hσ e
      (hd ℕ e) ξ η
  · -- Möbius maps
    obtain ⟨r, Γ, z, hr, hΓ, hΓc, hz, h⟩ := exists_secondQuantisation hc (hRmob g m hm) (hW g)
    refine ⟨r, Γ, z, fun S x ↦ ?_, hΓ, hΓc, hz, fun x ↦ (hV g x).trans (h _)⟩
    rw [hr, ← funext hm]
    exact hRmem g S x

end CftAnyons
