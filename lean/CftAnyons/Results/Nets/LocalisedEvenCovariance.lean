/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.ImplementerContinuity
import CftAnyons.Results.Fermion.ShaleStinespring
import CftAnyons.Results.Nets.FixedArcImplementers
import CftAnyons.Results.Nets.LocalisedEvenDuality
import CftAnyons.Results.Nets.MobiusDiffeo
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Diffeomorphism covariance of the even net of a fermionic standard localisation

Let `V` be a fermionic standard localisation of a Hilbert space `h` on the circle, `(c, Ω)` a Fock
representation of `h`, `j` an even part and `A` a local Möbius-covariant net whose algebra of an arc
`I` is the even algebra of `V I`. Let the circle diffeomorphisms act on `h` by real-linear
isometries `R g`, up to signs, that move the spaces `V S`. If the antilinear parts of the `R g` are
Hilbert–Schmidt, and continuous along smooth families, then `R g` has a unitary implementer `W g` on
the Fock space.

* Interpolation between the lifts of `1` and `g` joins `R 1`, which is a sign, to `R g`. So `W g`
  restricts to a unitary `Y g` of the even part.
* A sign of `R g` is implemented by a parity, which is the identity on the even part. So the signs
  do not matter for `Y g`: it is multiplicative up to a phase, continuous up to phases along smooth
  families, and it commutes with the algebra of the complementary arc if `g` is localised in an arc.
  By Haag duality it then lies in the algebra of the arc.
* If `g` is the Möbius map of a matrix `s`, then `R g` is `u s` up to a sign, by hypothesis. So
  `Y g` is the Möbius representation of the net up to a phase.

## Main results

* `CftAnyons.IsFermionicLocalisation.exists_diffeomorphism_implementers`: the unitaries `Y g`, with
  the properties of a diffeomorphism covariant net and their relation to `R g`.
* `CftAnyons.IsFermionicLocalisation.isDiffeomorphismCovariant`: the net is diffeomorphism
  covariant.

`module: localised-even-covariance`
-/

@[expose] public section

open Filter Set Topology
open scoped ClosedSubmodule ContDiff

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

/-- If the isometries `R g` are multiplicative up to signs, `R 1` is a sign. So its antilinear part
vanishes. -/
private theorem tsum_antilinear_one_eq_zero {ι : Type*} (e : ι → h)
    {R : circleDiffeoGroup → (h ≃ₗᵢ[ℝ] h)}
    (hRmul : ∀ g g' : circleDiffeoGroup, ∃ σ : ℤˣ, ∀ x, R g (R g' x) = σ • R (g * g') x) :
    ∑' i, ‖R 1 (e i) + Complex.I • R 1 (Complex.I • e i)‖ₑ ^ 2 = 0 := by
  obtain ⟨σ, hσ⟩ := hRmul 1 1
  have h₁ (x : h) : R 1 x = σ • x := by
    obtain ⟨y, rfl⟩ := (R 1).surjective x
    simpa using hσ y
  have h₀ (x : h) : R 1 x + Complex.I • R 1 (Complex.I • x) = 0 := by
    rw [h₁, h₁, smul_comm Complex.I σ, ← smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, smul_zero]
  simp [h₀]

/-- An isometry that preserves membership between two sets maps one onto the other. -/
private theorem image_eq_of_mem_iff (R : h ≃ₗᵢ[ℝ] h) {S T : Set h} (hR : ∀ x, R x ∈ T ↔ x ∈ S) :
    R '' S = T := by
  ext y
  obtain ⟨x, rfl⟩ := R.surjective y
  rw [R.injective.mem_set_image, hR]

/-- If `W` implements `R` on the Fock space and restricts to `Y` on the even part, then `Y`
conjugates the even algebra of `S` to the even algebra of `R '' S`. -/
private theorem image_conj_evenAlgebra {R : h → h} {W : F ≃ₗᵢ[ℂ] F}
    (hW : ∀ f x, W (c f x) = c (R f) (W x)) {Y : H ≃ₗᵢ[ℂ] H} (hY : ∀ x, j (Y x) = W (j x))
    (S : Set h) :
    (fun a : H →L[ℂ] H ↦ (Y : H →L[ℂ] H) * a * star (Y : H →L[ℂ] H)) ''
      (evenAlgebra c j S : Set (H →L[ℂ] H)) = evenAlgebra c j (R '' S) := by
  refine (image_congr fun a _ ↦ ?_).trans (image_evenAlgebra W hW Y hY S)
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

end

/-- **The implementers of the diffeomorphisms.** The circle diffeomorphisms act on the one-particle
space by the real-linear isometries `R g`, up to signs. The hypotheses on `R` say that `R g` moves
the space of `S` to that of `g S`, is a sign on the vectors localised where `g` does nothing, has a
Hilbert–Schmidt antilinear part, is continuous along smooth families, and is `u s` up to a sign if
`g` is the Möbius map of `s`. The hypothesis `hU` says that the Möbius representation of the net is
the second quantisation of `u` on the even part. Then there are unitaries `U g` with the properties
of a diffeomorphism covariant net, and each `U g` is the restriction to the even part of a unitary
of the Fock space that implements `R g`. `module: localised-even-covariance.implementers` -/
theorem IsFermionicLocalisation.exists_diffeomorphism_implementers {h : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    {κ : Type*} (e : HilbertBasis κ ℂ h)
    (R : circleDiffeoGroup → (h ≃ₗᵢ[ℝ] h))
    (hRV : ∀ (g : circleDiffeoGroup) (S : Set (OnePoint ℝ)) (x : h),
      R g x ∈ V (g.val '' S) ↔ x ∈ V S)
    (hRmul : ∀ g g' : circleDiffeoGroup, ∃ σ : ℤˣ, ∀ x, R g (R g' x) = σ • R (g * g') x)
    (hRloc : ∀ (g : circleDiffeoGroup) (I : ProperArc),
      closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
        ∃ σ : ℤˣ, ∀ x ∈ V I.compl, R g x = σ • x)
    (hRsum : ∀ g : circleDiffeoGroup,
      Summable fun k ↦ ‖R g (e k) + Complex.I • R g (Complex.I • e k)‖ ^ 2)
    (hRfam : ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ → ℝ)
      (d : S → circleDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ Φ p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (d s).val (circleTurnPoint t) = circleTurnPoint (Φ s t)) →
      (∃ σ : S → ℤˣ, ∀ x, Continuous fun s : S ↦ σ s • R (d s) x) ∧
      ∀ s₀ : S, Tendsto (fun s : S ↦ ∑' k, ‖(R (d s₀)).symm (R (d s) (e k)) +
          Complex.I • (R (d s₀)).symm (R (d s) (Complex.I • e k))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0))
    (hRu : ∀ (g : circleDiffeoGroup) (s : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ p, g.val p = (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) →
        ∃ σ : ℤˣ, ∀ x, R g x = σ • (u s : h →L[ℂ] h) x)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    (hU : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
        W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
          ∀ x, j ((A.U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
            W (j x)) :
    ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
      (LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
        (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
          (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
        ∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, ∃ g : circleDiffeoGroup,
          (∀ p, g.val p = m • p) ∧
            ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)) ∧
      ∀ g, ∃ W : F ≃ₗᵢ[ℂ] F, (∀ f x, W (c f x) = c (R g f) (W x)) ∧
        ∀ x, j ((U g : H →L[ℂ] H) x) = W (j x) := by
  choose W hW using fun g ↦ hc.exists_implementer hc (R g) e (hRsum g)
  have hY (g : circleDiffeoGroup) : ∃ Y : H ≃ₗᵢ[ℂ] H, ∀ x, j (Y x) = W g (j x) := by
    obtain ⟨Φ, d, hΦ, hd, ⟨s₀, hs₀⟩, s₁, rfl⟩ := exists_smooth_path g
    have : PreconnectedSpace (Icc (0 : Fin 1 → ℝ) 1) :=
      Subtype.preconnectedSpace (convex_Icc _ _).isPreconnected
    exact hc.even_of_preconnected hc hj hj (fun s ↦ R (d s)) e (hRfam 1 _ Φ d hΦ hd).2 (s₁ := s₀)
      (by rw [hs₀, tsum_antilinear_one_eq_zero e hRmul]; norm_num) s₁ _ (hW _)
  choose Y hY using hY
  have himp : LocalImplementers A.toCircleNet circleDiffeoGroup
      fun g ↦ Unitary.linearIsometryEquiv.symm (Y g) := by
    refine ⟨fun g I ↦ ?_, fun g I hI ↦ ?_, fun g g' ↦ ?_⟩
    · -- (D1) covariance
      change _ '' (A.algebras I : Set (H →L[ℂ] H)) = (A.algebras (I.map g.val) : Set (H →L[ℂ] H))
      rw [hA, hA]
      exact (image_conj_evenAlgebra (hW g) (hY g) _).trans (congrArg
        (fun S ↦ (evenAlgebra c j S : Set (H →L[ℂ] H))) (image_eq_of_mem_iff (R g) (hRV g I)))
    · -- (D2) locality, by Haag duality for the complementary arc
      obtain ⟨σ, hσ⟩ := hRloc g I hI
      have hmem := mem_commutant_of_sign hc hj (hW g) (hY g) hσ
      have hdual := hV.isHaagDual hc hj (A := A.toCircleNet) hA I.compl
      rw [ProperArc.compl_compl] at hdual
      rw [← hA] at hmem
      exact hdual ▸ hmem
    · -- (D3) products
      obtain ⟨σ, hσ⟩ := hRmul g g'
      obtain ⟨z, hz, h⟩ := exists_phase_of_sign hc hj (R₁ := fun x ↦ R g (R g' x))
        (W₁ := (W g').trans (W g)) (fun f x ↦ (congrArg (W g) (hW g' f x)).trans (hW g _ _))
        (hW (g * g')) hσ (U₁ := (Y g').trans (Y g)) (fun x ↦ by simp [hY]) (hY (g * g'))
      exact ⟨z, hz, ContinuousLinearMap.ext h⟩
  refine ⟨_, ⟨himp, fun n S Φ d hΦ hd ξ η ↦ ?_, fun g I ↦ himp.mem_commutant A g I,
    fun m ↦ ?_⟩, fun g ↦ ⟨W g, hW g, hY g⟩⟩
  · obtain ⟨⟨σ, hσ⟩, hs⟩ := hRfam n S Φ d hΦ hd
    exact continuous_norm_inner_of_sign hc hj (fun s ↦ hW (d s)) (fun s ↦ hY (d s)) hσ e hs ξ η
  · -- Möbius maps: `W g` and the second quantisation of `u s` implement `R g = ± u s`
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective m
    obtain ⟨g, hg⟩ := exists_circleDiffeo_eq_mobius
      (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
    obtain ⟨σ, hσ⟩ := hRu g s hg
    obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{_, _, 0} hc
    obtain ⟨z, hz, h⟩ := exists_phase_of_sign hc hj (hW g)
      (W₂ := Unitary.linearIsometryEquiv (Γ (u s)))
      (fun f x ↦ DFunLike.congr_fun ((hΓ (u s)).2 f) x) hσ (hY g)
      (U₂ := Unitary.linearIsometryEquiv
        (A.U (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)))
      fun x ↦ hU s (Γ (u s) : F →L[ℂ] F) (hΓ (u s)).1 (hΓ (u s)).2 x
    exact ⟨g, hg, z, hz, ContinuousLinearMap.ext h⟩

/-- **Diffeomorphism covariance of the even net of a fermionic standard localisation.** The
hypotheses are those of `IsFermionicLocalisation.exists_diffeomorphism_implementers`, which also
describes the implementers. `module: localised-even-covariance.covariant` -/
theorem IsFermionicLocalisation.isDiffeomorphismCovariant {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    {κ : Type*} (e : HilbertBasis κ ℂ h)
    (R : circleDiffeoGroup → (h ≃ₗᵢ[ℝ] h))
    (hRV : ∀ (g : circleDiffeoGroup) (S : Set (OnePoint ℝ)) (x : h),
      R g x ∈ V (g.val '' S) ↔ x ∈ V S)
    (hRmul : ∀ g g' : circleDiffeoGroup, ∃ σ : ℤˣ, ∀ x, R g (R g' x) = σ • R (g * g') x)
    (hRloc : ∀ (g : circleDiffeoGroup) (I : ProperArc),
      closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
        ∃ σ : ℤˣ, ∀ x ∈ V I.compl, R g x = σ • x)
    (hRsum : ∀ g : circleDiffeoGroup,
      Summable fun k ↦ ‖R g (e k) + Complex.I • R g (Complex.I • e k)‖ ^ 2)
    (hRfam : ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ → ℝ)
      (d : S → circleDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ Φ p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (d s).val (circleTurnPoint t) = circleTurnPoint (Φ s t)) →
      (∃ σ : S → ℤˣ, ∀ x, Continuous fun s : S ↦ σ s • R (d s) x) ∧
      ∀ s₀ : S, Tendsto (fun s : S ↦ ∑' k, ‖(R (d s₀)).symm (R (d s) (e k)) +
          Complex.I • (R (d s₀)).symm (R (d s) (Complex.I • e k))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0))
    (hRu : ∀ (g : circleDiffeoGroup) (s : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ p, g.val p = (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) →
        ∃ σ : ℤˣ, ∀ x, R g x = σ • (u s : h →L[ℂ] h) x)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    (hU : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
        W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
          ∀ x, j ((A.U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
            W (j x)) :
    A.IsDiffeomorphismCovariant :=
  (hV.exists_diffeomorphism_implementers u e R hRV hRmul hRloc hRsum hRfam hRu hc hj hA hU).imp
    fun _ h ↦ h.1

end CftAnyons
