/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.RamondAction
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.RamondIrreducible
import CftAnyons.Results.Nets.RamondLocalEquivalence
import CftAnyons.Results.Nets.RamondMobiusRepresentation
import CftAnyons.Results.Nets.RamondOneParticle
import CftAnyons.Results.Nets.RamondSector.Covariance
import CftAnyons.Results.Nets.RamondSector.Family
import CftAnyons.Results.Nets.RamondSector.Weights

/-!
# A sector of spin one sixteenth of the even part of one real free fermion

An antiperiodic function is cut at a point outside a proper arc and continued with period one. So
the products of two fields of periodic functions represent the even algebra of the arc. On every arc
this representation is unitarily equivalent to the identity. The maps for all arcs are a sector of
the net of the even algebras, with the conformal weight `1 / 16`.

## Main results

* `CftAnyons.mobiusCover.exists_isRamondCut_covariance`: Möbius maps move the cut of a function.
* `CftAnyons.exists_isMobiusSector_ramond`: the sector of spin `1 / 16`.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

open mobiusCover

/-- Every element `(g, f)` of the covering group acts on the one-particle vectors of antiperiodic
functions by a bounded complex-linear map `s`, which moves the localisation of the vectors. If `r`
is its action on the vectors of periodic functions and `y` is the periodic vector of `x` cut at `a`,
then `r y` is the periodic vector of `s x` cut at `f a`. `module: ramond-sector.covariance` -/
theorem mobiusCover.exists_isRamondCut_covariance (g : mobiusCover) :
    ∃ s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        s x ∈ majoranaSpace ((fun p ↦ toMobius g • p) '' S) ↔ x ∈ majoranaSpace S) ∧
      ∀ r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2, IsRamondAction g r →
        ∀ (a : ℝ) (x y : lp (fun _ : ℕ ↦ ℂ) 2), IsRamondCut a x y →
          IsRamondCut (g.1.2 a) (s x) (r y) := by
  obtain ⟨s, hs⟩ := exists_unitary_isRamondCut_covariance g
  exact ⟨s, hs⟩

/-- A common sign of two vectors does not change the product of their fields. -/
private theorem field_units_smul {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : h →ₗ[ℝ] (F →L[ℂ] F)) (σ : ℤˣ) (y y' : h)
    (v : F) : c (σ • y) (c (σ • y') v) = c y (c y' v) := by
  obtain rfl | rfl := Int.units_eq_one_or σ <;> simp

section family

variable {F H F₂ K : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
  {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
  {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
  {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
include hc hj hc₂ hj₂

/-- If a unitary `W` turns the products of two periodic fields, cut at `a`, into the products of the
fields of an arc, then the conjugation by `W` represents the latter by the former, for every cut
`a'` outside the arc: another cut changes both vectors by the same sign. -/
private theorem conj_generator {I : ProperArc} {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) {W : K ≃ₗᵢ[ℂ] H}
    (hW : ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a x y →
        IsRamondCut a x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j (W η) = c x (c x' (j (W ξ))))
    {x x' y y' : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ)))
    (hx' : x' ∈ majoranaSpace (I : Set (OnePoint ℝ))) (hy : IsRamondCut a' x y)
    (hy' : IsRamondCut a' x' y') (ξ : K) :
    j₂ (W.symm.conjStarAlgEquiv
      (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
        c₂ y (c₂ y' (j₂ ξ)) := by
  obtain ⟨σ, hσ⟩ := IsRamondCut.exists_eq_smul I ha ha'
  obtain ⟨B, hB, -⟩ := exists_isRamondCut_iff a
  have hBx (z) : IsRamondCut a z (B z) := (hB z _).mpr rfl
  obtain ⟨η, hη⟩ := hj₂.apply_mem_range hc₂ (B x) (B x') ξ
  have hWη : W η =
      (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) (W ξ) :=
    j.injective ((hW x hx x' hx' _ _ (hBx x) (hBx x') ξ η hη).trans
      (apply_adjoint_generator (hj.apply_mem_range hc) x x' (W ξ)).symm)
  change j₂ (W.symm ((adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
    j.toContinuousLinearMap) (W ξ))) = _
  rw [← hWη, W.symm_apply_apply, hη, hσ x hx _ _ (hBx x) hy, hσ x' hx' _ _ (hBx x') hy']
  exact (field_units_smul c₂ σ _ _ _).symm

/-- The conjugations for two nested arcs agree on the algebra of the smaller one. -/
private theorem conj_compatible {I J : ProperArc} (hIJ : I ≤ J) {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (J : Set (OnePoint ℝ))) {W W' : K ≃ₗᵢ[ℂ] H}
    (hW : ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a x y →
        IsRamondCut a x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j (W η) = c x (c x' (j (W ξ))))
    (hW' : ∀ x ∈ majoranaSpace (J : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace (J : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a' x y →
        IsRamondCut a' x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j (W' η) = c x (c x' (j (W' ξ))))
    {b : H →L[ℂ] H} (hb : b ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    W.symm.conjStarAlgEquiv b = W'.symm.conjStarAlgEquiv b := by
  have hsub : (I : Set (OnePoint ℝ)) ⊆ J := hIJ
  have hmono : majoranaSpace (I : Set (OnePoint ℝ)) ≤ majoranaSpace (J : Set (OnePoint ℝ)) :=
    majoranaSpace_mono (by simp [Set.sdiff_eq_empty.mpr hsub])
  obtain ⟨B, hB, -⟩ := exists_isRamondCut_iff a'
  have h := hj.intertwines_conjStarAlgEquiv hc W W' 1 (1 : K →L[ℂ] K)
    (S := majoranaSpace (I : Set (OnePoint ℝ))) (fun x hx x' hx' b hb ↦ by
      have h₁ := conj_generator hc hj hc₂ hj₂ ha (fun h ↦ ha' (hsub h)) hW hx hx'
        ((hB x _).mpr rfl) ((hB x' _).mpr rfl)
      have h₂ := conj_generator hc hj hc₂ hj₂ ha' ha' hW' (hmono hx) (hmono hx')
        ((hB x _).mpr rfl) ((hB x' _).mpr rfl)
      simp only [OneMemClass.coe_one, star_one, one_mul, mul_one, hb]
      exact ContinuousLinearMap.ext fun ξ ↦ j₂.injective ((h₁ ξ).trans (h₂ ξ).symm)) b hb
  simpa using h

/-- The covering group intertwines the conjugations for an arc and for its image. -/
private theorem conj_covariant {A : LocalMobiusNet H}
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
      (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x))
    (γ : mobiusCover) {r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hr : IsRamondAction γ r) {v : K →L[ℂ] K}
    (hv : ∀ y y' ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j₂ (v η) = c₂ (r y) (c₂ (r y') (j₂ (v ξ))))
    {I : ProperArc} {a a' : ℝ} (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ ((toMobius γ • I : ProperArc) : Set (OnePoint ℝ)))
    {W W' : K ≃ₗᵢ[ℂ] H}
    (hW : ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a x y →
        IsRamondCut a x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j (W η) = c x (c x' (j (W ξ))))
    (hW' : ∀ x ∈ majoranaSpace ((toMobius γ • I : ProperArc) : Set (OnePoint ℝ)),
      ∀ x' ∈ majoranaSpace ((toMobius γ • I : ProperArc) : Set (OnePoint ℝ)), ∀ y y',
        IsRamondCut a' x y → IsRamondCut a' x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
          j (W' η) = c x (c x' (j (W' ξ)))) :
    ∀ b ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))),
      v * W.symm.conjStarAlgEquiv b = W'.symm.conjStarAlgEquiv
        ((A.U (toMobius γ) : H →L[ℂ] H) * b * star (A.U (toMobius γ) : H →L[ℂ] H)) * v := by
  obtain ⟨s, hs, hcut⟩ := exists_unitary_isRamondCut_covariance γ
  obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{0, _, 0} hc
  obtain ⟨B, hB, -⟩ := exists_isRamondCut_iff a
  have hUW := hU (toMobius γ) s (Γ s) hs (hΓ s).1 (hΓ s).2
  have hΓc (f x) : (Γ s : F →L[ℂ] F) (c f x) = c (s.1 f) ((Γ s : F →L[ℂ] F) x) :=
    DFunLike.congr_fun ((hΓ s).2 f) x
  have hgen (f g x) := apply_adjoint_generator (hj.apply_mem_range hc) f g x
  have hout : circleTurnPoint (γ.1.2 a) ∉ ((toMobius γ • I : ProperArc) : Set (OnePoint ℝ)) := by
    rw [coe_mobius_smul_arc, ← toMobius_smul_circleTurnPoint]
    exact fun h ↦ ha ((MulAction.injective (toMobius γ)).mem_set_image.mp h)
  have hmem {x} (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ))) :
      s.1 x ∈ majoranaSpace ((toMobius γ • I : ProperArc) : Set (OnePoint ℝ)) := by
    rw [coe_mobius_smul_arc]
    exact (hs _ x).mpr hx
  refine hj.intertwines_conjStarAlgEquiv hc W W' (A.U (toMobius γ)) v fun x hx x' hx' b hb ↦ ?_
  have hconj : (A.U (toMobius γ) : H →L[ℂ] H) * b * star (A.U (toMobius γ) : H →L[ℂ] H) =
      adjoint j.toContinuousLinearMap ∘L (c (s.1 x) * c (s.1 x')) ∘L j.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun z ↦
      j.injective (Eq.trans ?_ (hgen (s.1 x) (s.1 x') z).symm)
    have hz : (A.U (toMobius γ) : H →L[ℂ] H) (star (A.U (toMobius γ) : H →L[ℂ] H) z) = z :=
      DFunLike.congr_fun (Unitary.coe_mul_star_self (A.U (toMobius γ))) z
    subst hb
    refine (hUW _).trans ((congrArg (Γ s : F →L[ℂ] F) (hgen x x' _)).trans ((hΓc _ _).trans ?_))
    exact congrArg (c (s.1 x)) ((hΓc _ _).trans
      (congrArg (c (s.1 x')) ((hUW _).symm.trans (congrArg j hz))))
  have hBx (z) : IsRamondCut a z (B z) := (hB z _).mpr rfl
  refine ContinuousLinearMap.ext fun ξ ↦ j₂.injective ?_
  rw [hconj]
  refine (hv _ _ ξ _
    (hb ▸ conj_generator hc hj hc₂ hj₂ ha ha hW hx hx' (hBx x) (hBx x') ξ)).trans ?_
  exact (conj_generator hc hj hc₂ hj₂ ha' hout hW' (hmem hx) (hmem hx')
    (hcut r hr a _ _ (hBx x)) (hcut r hr a _ _ (hBx x')) (v ξ)).symm

end family

/-- The sector, from the local equivalence of the two structures on an arc and the representation of
the covering group on the even part of the periodic Fock space. -/
private theorem exists_isMobiusSector_of_ramond {F H F₂ K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
      (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x))
    (hloc : ∀ (I : ProperArc) {a : ℝ} (_ : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))),
      ∃ W : K ≃ₗᵢ[ℂ] H, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y', IsRamondCut a x y →
          IsRamondCut a x' y' → ∀ ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
            j (W η) = c x (c x' (j (W ξ))))
    (hact : ∃ r : mobiusCover →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ (g : mobiusCover) (s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g s ↔ ∀ y, s y = r g y) ∧
      (∀ y, Continuous fun g ↦ r g y) ∧
      ∀ (x : ℝ) (n : ℕ), r (rot x) (lp.single 2 n 1) =
        Complex.exp (2 * Real.pi * n * x * Complex.I) • lp.single 2 n 1)
    (hrep : ∃ (V : mobiusCover →* unitary (K →L[ℂ] K))
        (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K),
      (∀ ξ : K, Continuous fun g ↦ (V g : K →L[ℂ] K) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y y' ξ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) →
          j₂ ((V g : K →L[ℂ] K) η) = c₂ (r y) (c₂ (r y') (j₂ ((V g : K →L[ℂ] K) ξ)))) ∧
      ∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}), (V (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 16) ∧
      (∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}), (V (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S) ∧
      ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
          ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ,
            j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
              j.toContinuousLinearMap) ξ) = c₂ y (c₂ y' (j₂ ξ)) := by
  obtain ⟨V, b, hcont, hV, hrot⟩ := hrep
  obtain ⟨r, hr, -, -⟩ := hact
  have hact' (γ : mobiusCover) : ∃ r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsRamondAction γ r :=
    ⟨((r γ).toContinuousLinearEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (hr γ _).mpr fun _ ↦ rfl⟩
  have hout (I : ProperArc) : ∃ a : ℝ, circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) := by
    obtain ⟨p, hp⟩ := I.2.2.2
    obtain ⟨a, rfl⟩ := circleTurnPoint_surjective p
    exact ⟨a, interior_subset hp⟩
  choose a ha using hout
  choose W hW using fun I ↦ hloc I (ha I)
  obtain ⟨hheat, hweight⟩ := heat_and_conformalWeight_of_ramond_energies hrot
  have hgen {I : ProperArc} {a' : ℝ} (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) {x x'}
      (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ)))
      (hx' : x' ∈ majoranaSpace (I : Set (OnePoint ℝ))) {y y'} (hy : IsRamondCut a' x y)
      (hy' : IsRamondCut a' x' y') (ξ : K) :=
    conj_generator hc hj hc₂ hj₂ (ha I) ha' (hW I) hx hx' hy hy' ξ
  refine ⟨fun I ↦ (W I).symm.conjStarAlgEquiv, V, b, ?_, hheat, hweight, hrot,
    fun I a' ha' x hx x' hx' y y' hy hy' ξ ↦ hgen ha' hx hx' hy hy' ξ⟩
  exact
    { nontrivial := ⟨b ⟨∅, by simp⟩, 0, b.orthonormal.ne_zero _⟩
      family :=
        { rep := fun I _ ↦ A.toCircleNet.isLocallyNormalRep_conjStarAlgEquiv {I} (W I)
          compatible := fun I _ J _ hIJ X hX ↦
            conj_compatible hc hj hc₂ hj₂ hIJ (ha I) (ha J) (hW I) (hW J) (hA I ▸ hX) }
      localisable := fun J ↦ ⟨W J, fun X _ ξ ↦ (W J).apply_symm_apply (X (W J ξ))⟩
      irreducible := fun T hT ↦ hc₂.eq_smul_one_of_ramond hj₂
        fun I a' ha' x hx x' hx' y y' hy hy' ξ η hη ↦ by
          have hX := hT I _ (hA I ▸ generator_mem_evenAlgebra c j hx hx')
          obtain rfl := j₂.injective (hη.trans (hgen ha' hx hx' hy hy' ξ).symm)
          exact (congrArg j₂ (DFunLike.congr_fun hX.eq ξ)).trans (hgen ha' hx hx' hy hy' (T ξ))
      continuous := hcont
      covariant := fun γ I X hX ↦ by
        obtain ⟨r, hr⟩ := hact' γ
        rw [conj_covariant hc hj hc₂ hj₂ hU γ hr (hV γ r hr) (ha I) (ha _) (hW I) (hW _) X
          (hA I ▸ hX), mul_assoc]
        exact (congrArg (_ * ·) (Unitary.coe_mul_star_self (V γ))).trans (mul_one _)
      positiveEnergy := fun q hq ↦ by_contra fun h ↦ by linarith [hweight.2 h] }

/-- **A sector of spin `1 / 16` of the even part of one real free fermion.** Let `A` be a net on the
even part of a Fock representation whose arc algebras are the even algebras and whose representation
of the Möbius group is that of the second quantised Möbius maps. On the even part of a second Fock
representation there is an irreducible Möbius covariant sector of `A` with positive energy,
trace-class heat and conformal weight `1 / 16`. It represents the product of two antiperiodic fields
of an arc by the product of the two periodic fields that arise by a cut outside the arc.
`module: ramond-sector.sector` -/
theorem exists_isMobiusSector_ramond {F H F₂ K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
      (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 16) ∧
      (∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}), (V (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S) ∧
      ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
          ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ,
            j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
              j.toContinuousLinearMap) ξ) =
              c₂ y (c₂ y' (j₂ ξ)) :=
  exists_isMobiusSector_of_ramond hc hj hc₂ hj₂ hA hU
    (fun I _ ha ↦ hc.exists_ramond_localisation hj hc₂ hj₂ I ha)
    mobiusCover.exists_isRamondAction (hc₂.exists_ramond_representation hj₂)

end CftAnyons
