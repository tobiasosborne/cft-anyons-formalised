/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.MajoranaMultipletSpace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertSchmidtSum
import CftAnyons.ForMathlib.PiLpCopies
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MajoranaSpaceRigidity
import CftAnyons.Results.Nets.SpinorDiffeos
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The symmetries of the one-particle space of several real fermions

Module `multiplet-diffeos`. The group `SL(2, ℝ)` and the circle diffeomorphisms act on the
one-particle space of one real fermion, the first by unitaries `v g` and the second by real-linear
isometries `Q g`, up to a sign. For finitely many fermions they act in every component. The signs do
not depend on the vector, so one sign serves all components, and the Hilbert–Schmidt sum of the
antilinear part is the one for a single fermion times the number of fermions.

If the diffeomorphism `g` is the Möbius transformation of the matrix `s`, then `Q g` is `v s` up to
a sign. For one fermion, `(v s)⁻¹ Q g` is complex linear and preserves every localised space, so it
is a real scalar. For several fermions this rigidity is false, and the claim is inherited from the
components.

## Main results

* `CftAnyons.exists_multiplet_symmetries`: the two actions and their properties.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff ENNReal

namespace CftAnyons

section copies

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- The real-linear isometry `T`, applied in every component. -/
private noncomputable abbrev copies (ι : Type*) [Fintype ι] (T : E ≃ₗᵢ[ℝ] E) :
    (PiLp 2 fun _ : ι ↦ E) ≃ₗᵢ[ℝ] PiLp 2 fun _ : ι ↦ E :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ T

/-- The antilinear part of `T`, applied in every component, on a vector with one component. -/
private theorem copies_antilinear_single [DecidableEq ι] (T : E ≃ₗᵢ[ℝ] E) (i : ι) (u : E) :
    copies ι T (PiLp.single 2 i u) + Complex.I • copies ι T (Complex.I • PiLp.single 2 i u) =
      PiLp.single 2 i (T u + Complex.I • T (Complex.I • u)) := by
  let x : PiLp 2 fun _ : ι ↦ E := PiLp.single 2 i u
  refine PiLp.ext fun j ↦ ?_
  change T (x j) + Complex.I • T (Complex.I • x j) = _
  by_cases hj : j = i
  · subst hj
    simp [x]
  · simp [x, hj]

/-- The Hilbert–Schmidt sum of the antilinear part of `T`, applied in every component, is the one of
`T` times the number of components, in every Hilbert basis. -/
private theorem tsum_copies_antilinear [CompleteSpace E] [DecidableEq ι] {κ κ' : Type*}
    (T : E ≃ₗᵢ[ℝ] E) (b : HilbertBasis κ ℂ E) (d : HilbertBasis (κ × ι) ℂ (PiLp 2 fun _ : ι ↦ E))
    (hd : ∀ k i, d (k, i) = PiLp.single 2 i (b k))
    (e : HilbertBasis κ' ℂ (PiLp 2 fun _ : ι ↦ E)) :
    ∑' k, ‖copies ι T (e k) + Complex.I • copies ι T (Complex.I • e k)‖ₑ ^ 2 =
      Fintype.card ι * ∑' k, ‖T (b k) + Complex.I • T (Complex.I • b k)‖ₑ ^ 2 := by
  have h (p : κ × ι) : ‖copies ι T (d p) + Complex.I • copies ι T (Complex.I • d p)‖ₑ ^ 2 =
      ‖T (b p.1) + Complex.I • T (Complex.I • b p.1)‖ₑ ^ 2 := by
    rw [hd p.1 p.2, copies_antilinear_single, ← ofReal_norm, PiLp.norm_single, ofReal_norm]
  refine (tsum_enorm_antilinear_eq e d
    (copies ι T).toContinuousLinearEquiv.toContinuousLinearMap).trans ((tsum_congr h).trans ?_)
  refine (tsum_prod (f := fun k (_ : ι) ↦
    ‖T (b k) + Complex.I • T (Complex.I • b k)‖ₑ ^ 2)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- A real-linear isometry that commutes with the multiplication by `i` is complex linear. -/
private theorem map_smul_of_map_I_smul (T : E ≃ₗᵢ[ℝ] E)
    (hT : ∀ x, T (Complex.I • x) = Complex.I • T x) (c : ℂ) (x : E) : T (c • x) = c • T x := by
  rw [← Complex.re_add_im c, add_smul, add_smul, map_add, mul_smul, mul_smul, Complex.coe_smul,
    Complex.coe_smul, map_smul, map_smul, hT, Complex.coe_smul, Complex.coe_smul]

end copies

/-- **One fermion.** A real-linear isometry `Q` of the one-particle space that commutes with `i` and
moves the localised spaces as the unitary `v` does is `v` up to a sign. -/
private theorem exists_sign_of_majoranaSpace
    (Q : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2)
    (v : unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
    (hI : ∀ x, Q (Complex.I • x) = Complex.I • Q x) (f : Set (OnePoint ℝ) → Set (OnePoint ℝ))
    (hQ : ∀ S x, Q x ∈ majoranaSpace (f S) ↔ x ∈ majoranaSpace S)
    (hv : ∀ S x, (v : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈ majoranaSpace (f S) ↔
      x ∈ majoranaSpace S) :
    ∃ σ : ℤˣ, ∀ x, Q x = σ • (v : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x := by
  let Q' : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { Q with map_smul' := map_smul_of_map_I_smul Q hI }
  let V := Unitary.linearIsometryEquiv v
  let T : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := Q'.trans V.symm
  have hVT (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      (v : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (T x) = Q x :=
    V.apply_symm_apply (Q x)
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_majoranaSpace
    (T := T.toContinuousLinearEquiv.toContinuousLinearMap) fun S x hx ↦
      (hv S (T x)).mp <| by rw [hVT]; exact (hQ S x).mpr hx
  have hT (x : lp (fun _ : ℕ ↦ ℂ) 2) : T x = (a : ℂ) • x := congr($ha x)
  have ha' : |a| = 1 := by
    have h := T.norm_map (ell2Basis ℕ 0)
    rwa [hT, norm_smul, (ell2Basis ℕ).orthonormal.1 0, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h
  rcases eq_or_eq_neg_of_abs_eq ha' with rfl | rfl
  · exact ⟨1, fun x ↦ by rw [← hVT, hT, Complex.ofReal_one, one_smul, one_smul]⟩
  · exact ⟨-1, fun x ↦ by
      rw [← hVT, hT, map_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
        Units.neg_smul, one_smul]⟩

/-- **The symmetries of the one-particle space of finitely many real fermions.** The group
`SL(2, ℝ)` acts by unitaries `u g` and the circle diffeomorphisms act by real-linear isometries
`R g`, up to signs. Both move the localised spaces with the points of the circle, the rotations have
the energies `n + 1 / 2`, a diffeomorphism that fixes the points outside an arc acts there as a
sign, the antilinear parts of the `R g` are Hilbert–Schmidt and depend continuously on smooth
parameters, `R g` is `u s` up to a sign if `g` is the Möbius transformation of `s`, and `R g`
applies one isometry of the one-particle space of a single fermion in every component.
`module: multiplet-diffeos.exists` -/
theorem exists_multiplet_symmetries (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary
        ((PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2))
      (R : circleDiffeoGroup → ((PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ]
        PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
      ((u (-1) : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) = -1) ∧
      (∀ x, Continuous fun g ↦ (u g : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x),
        (u g : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
            PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) x ∈
          majoranaMultipletSpace ι
          ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
            x ∈ majoranaMultipletSpace ι S) ∧
      (∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) =
          !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
        ∀ (n : ℕ) (i : ι), (u g : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
            PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)
            (PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) •
              PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (∀ (g : circleDiffeoGroup) (S : Set (OnePoint ℝ)) (x),
        R g x ∈ majoranaMultipletSpace ι (g.val '' S) ↔ x ∈ majoranaMultipletSpace ι S) ∧
      (∀ g g' : circleDiffeoGroup, ∃ σ : ℤˣ, ∀ x, R g (R g' x) = σ • R (g * g') x) ∧
      (∀ (g : circleDiffeoGroup) (I : ProperArc),
        closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
          ∃ σ : ℤˣ, ∀ x ∈ majoranaMultipletSpace ι I.compl, R g x = σ • x) ∧
      (∀ (g : circleDiffeoGroup) (κ : Type)
        (e : HilbertBasis κ ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖R g (e k) + Complex.I • R g (Complex.I • e k)‖ ^ 2) ∧
      (∀ (n : ℕ) (S : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ → ℝ) (d : S → circleDiffeoGroup),
        (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ Φ p.1 p.2) (s, t)) →
        (∀ (s : S) (t : ℝ), (d s).val (circleTurnPoint t) = circleTurnPoint (Φ s t)) →
        (∃ σ : S → ℤˣ, ∀ x, Continuous fun s : S ↦ σ s • R (d s) x) ∧
        ∀ (κ : Type) (e : HilbertBasis κ ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (s₀ : S),
          Tendsto (fun s : S ↦ ∑' k, ‖(R (d s₀)).symm (R (d s) (e k)) +
            Complex.I • (R (d s₀)).symm (R (d s) (Complex.I • e k))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0)) ∧
      (∀ (g : circleDiffeoGroup) (s : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        (∀ p, g.val p = (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) →
          ∃ σ : ℤˣ, ∀ x, R g x = σ • (u s : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
              PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
      ∀ g : circleDiffeoGroup, ∃ Q : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
        ∀ x i, R g x i = Q (x i) := by
  obtain ⟨v, hv₁, hvc, hvS, hvθ⟩ := exists_spinor_mobius
  obtain ⟨Q, hQS, hQm, hQI, hQs, hQc, hQi⟩ := exists_spinor_circleDiffeo
  obtain ⟨d, hd⟩ := exists_hilbertBasis_multiplet ι
  have hd' (n : ℕ) (i : ι) : d (n, i) = PiLp.single 2 i (ell2Basis ℕ n) := by
    rw [hd, ell2Basis_apply]
  refine ⟨v.unitaryPiLp ι, fun g ↦ copies ι (Q g), ?_, fun x ↦ ?_, fun g S x ↦ ?_,
    fun θ g hg n i ↦ ?_, fun g S x ↦ ?_, fun g g' ↦ ?_, fun g I hI ↦ ?_, fun g κ e ↦ ?_,
    fun n S Φ D hΦ hD ↦ ⟨?_, fun κ e s₀ ↦ ?_⟩, fun g s hs ↦ ?_, fun g ↦ ⟨Q g, fun _ _ ↦ rfl⟩⟩
  · refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
    exact congr($hv₁ (x i))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hvc (x i))
  · exact forall_congr' fun i ↦ hvS g S (x i)
  · let y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2 := PiLp.single 2 i (lp.single 2 n 1)
    refine PiLp.ext fun j ↦ ?_
    change (v g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (y j) =
      Complex.exp ((n + 1 / 2) * θ * Complex.I) • y j
    by_cases hj : j = i
    · subst hj
      simpa only [y, PiLp.single_eq_same] using hvθ θ g hg n
    · simp [y, hj]
  · exact forall_congr' fun i ↦ hQS g S (x i)
  · obtain ⟨σ, hσ⟩ := hQm g g'
    exact ⟨σ, fun x ↦ PiLp.ext fun i ↦ hσ (x i)⟩
  · obtain ⟨σ, hσ⟩ := hQI g I hI
    exact ⟨σ, fun x hx ↦ PiLp.ext fun i ↦ hσ (x i) (hx i)⟩
  · refine summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mpr ?_
    refine (tsum_copies_antilinear (Q g) (ell2Basis ℕ) d hd' e).trans_ne ?_
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mp (hQs g ℕ (ell2Basis ℕ)))
  · obtain ⟨σ, hσ⟩ := (hQc n S Φ D hΦ hD).1
    exact ⟨σ, fun x ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hσ (x i))⟩
  · have h := ENNReal.Tendsto.const_mul (a := (Fintype.card ι : ℝ≥0∞))
      ((hQc n S Φ D hΦ hD).2 ℕ (ell2Basis ℕ) s₀) (.inr (ENNReal.natCast_ne_top _))
    rw [mul_zero] at h
    exact h.congr fun s ↦ (tsum_copies_antilinear ((Q (D s)).trans (Q (D s₀)).symm)
      (ell2Basis ℕ) d hd' e).symm
  · obtain ⟨σ, hσ⟩ := exists_sign_of_majoranaSpace (Q g) (v s) (hQi g s hs) (g.val '' ·) (hQS g)
      fun S x ↦ by
        rw [Set.image_congr fun p _ ↦ hs p]
        exact hvS s S x
    exact ⟨σ, fun x ↦ PiLp.ext fun i ↦ hσ (x i)⟩

end CftAnyons
