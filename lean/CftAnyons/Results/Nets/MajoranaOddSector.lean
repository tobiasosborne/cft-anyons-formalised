/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.OddPartRules
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.MajoranaOddSector.ArcCommutant
import CftAnyons.Results.Nets.MajoranaOddSector.ChargedFamily
import CftAnyons.Results.Nets.MajoranaOddSector.OddHeat
import CftAnyons.Results.Nets.MajoranaOddSector.OddRotations
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SectorExamples

/-!
# The odd part of the real free fermion is a sector of the even part with spin one half

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, the one-particle space of the real fermion on the
circle, `j : H → F` an even part and `j₁ : K → F` an isometry onto the odd part. The even algebras
of the arcs are a net on `H`. The restrictions of the products of two fields to the odd part are an
irreducible covariant sector of this net with spin `1 / 2`, and no bounded operator other than zero
intertwines it with the vacuum.

## Main results

* `CftAnyons.IsFockRep.exists_eq_smul_add_smul_parity_of_arcs`: the commutant of the products of two
  fields localised in one arc.
* `CftAnyons.exists_isCovariantSector_majoranaOdd`: the sector, with a Hilbert basis of eigenvectors
  of its heat.
* `CftAnyons.eq_zero_of_intertwines_majoranaOdd`: there is no intertwiner to the vacuum.
* `CftAnyons.exists_isCovariantSector_vacuum_majoranaOdd`: the vacuum and the odd part as two
  sectors of one completely rational net.
-/

@[expose] public section

universe u

open ContinuousLinearMap

namespace CftAnyons

/-- An operator that commutes with the products of two fields localised in one arc, for every
proper arc, is a combination of the identity and the parity.
`module: majorana-odd-sector.commutant` -/
theorem IsFockRep.exists_eq_smul_add_smul_parity_of_arcs {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {S : F →L[ℂ] F}
    (hS : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), Commute S (c f * c g)) :
    ∃ z w : ℂ, S = z • 1 + w • P :=
  hc.exists_eq_smul_add_smul_parity hP hPc (hc.commute_field_mul_field_of_arcs hS)

private theorem adjoint_apply_self {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (k : K →ₗᵢ[ℂ] F) (ξ : K) : adjoint k.toContinuousLinearMap (k ξ) = ξ :=
  DFunLike.congr_fun (k.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp k.norm_map) ξ

/-- Let the range of `k` be invariant under the products of two fields. An operator that intertwines
the products of two fields localised in one arc, for every proper arc, on the ranges of `k` and `l`
is a combination of the identity and the parity. -/
private theorem exists_apply_eq_smul_add_smul_parity {F K H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {k : K →ₗᵢ[ℂ] F} {l : H →ₗᵢ[ℂ] F}
    (hk : ∀ f g ξ, c f (c g (k ξ)) ∈ Set.range k) {T : K →L[ℂ] H}
    (hT : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ ξ,
        l (T (adjoint k.toContinuousLinearMap (c f (c g (k ξ))))) = c f (c g (l (T ξ)))) :
    ∃ z w : ℂ, ∀ ξ, l (T ξ) = z • k ξ + w • P (k ξ) := by
  -- the products commute with the projection onto the range of `k`
  have hred (f g : lp (fun _ : ℕ ↦ ℂ) 2) (y : F) :
      adjoint k.toContinuousLinearMap (c f (c g y)) =
        adjoint k.toContinuousLinearMap (c f (c g (k (adjoint k.toContinuousLinearMap y)))) := by
    refine ext_inner_left ℂ fun η ↦ ?_
    obtain ⟨ζ, hζ⟩ := hk g f η
    have hmove (x : F) : inner ℂ (k η) (c f (c g x)) = inner ℂ (k ζ) x := by
      rw [hζ]
      exact ((hc.isSelfAdjoint f).isSymmetric _ _).symm.trans
        ((hc.isSelfAdjoint g).isSymmetric _ _).symm
    rw [adjoint_inner_right, adjoint_inner_right]
    refine (hmove y).trans (Eq.trans ?_ (hmove _).symm)
    rw [k.inner_map_map]
    exact (adjoint_inner_right k.toContinuousLinearMap ζ y).symm
  obtain ⟨z, w, h⟩ := hc.exists_eq_smul_add_smul_parity_of_arcs hP hPc
    (S := l.toContinuousLinearMap ∘L T ∘L adjoint k.toContinuousLinearMap) fun I f hf g hg ↦
      ContinuousLinearMap.ext fun y ↦
        (congrArg (fun x ↦ l (T x)) (hred f g y)).trans (hT I f hf g hg _)
  refine ⟨z, w, fun ξ ↦ ?_⟩
  have := DFunLike.congr_fun h (k ξ)
  change l (T (adjoint k.toContinuousLinearMap (k ξ))) = _ at this
  rwa [adjoint_apply_self] at this

section sector

variable {F H K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

/-- An operator out of the odd part that intertwines the represented products of two fields with
the products on the range of `l` is a multiple of `j₁`, as a map into `F`. -/
private theorem exists_apply_eq_smul_odd (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {l : E →ₗᵢ[ℂ] F}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)))
    {T : K →L[ℂ] E} (hT : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
        l (T (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x)) =
          c f (c g (l (T x)))) : ∃ z : ℂ, ∀ ξ, l (T ξ) = z • j₁ ξ := by
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  obtain ⟨z, w, h⟩ := exists_apply_eq_smul_add_smul_parity hc hP hPc (k := j₁) (l := l) (T := T)
    (fun f g ξ ↦ (hj.apply_mem_range_of_orthogonal hc hj₁ f g ξ).1) fun I f hf g hg ξ ↦ by
      rw [← hT I f hf g hg, ← hπ I f hf g hg, adjoint_apply_self]
  refine ⟨z - w, fun ξ ↦ ?_⟩
  have hξ : j₁ ξ ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨ξ, rfl⟩
  rw [h, (hc.mem_range_iff hj hP hPc _).2.mp hξ, smul_neg, sub_smul, sub_eq_add_neg]

/-- Every arc has a one-particle unit vector that is real orthogonal to its space. -/
private theorem exists_norm_eq_one_orthogonal (I : ProperArc) :
    ∃ g : lp (fun _ : ℕ ↦ ℂ) 2, ‖g‖ = 1 ∧
      ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)), (inner ℂ f g).re = 0 := by
  obtain ⟨g, hg, hg1⟩ := exists_norm_eq_one_mem_majoranaSpace I.compl
  rw [← majoranaSpace_arc_orthogonal] at hg
  exact ⟨g, hg1, ClosedSubmodule.mem_orthogonal_iff_re.mp hg⟩

private theorem majoranaSpace_mono_arc : Monotone fun I : ProperArc ↦
    (majoranaSpace (I : Set (OnePoint ℝ)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun I J hIJ ↦
  majoranaSpace_mono (S := (I : Set (OnePoint ℝ))) (T := J)
    (by rw [Set.sdiff_eq_empty.mpr hIJ]; exact Set.finite_empty)

/-- The even algebras of the arcs have only scalars as their common commutant. -/
private theorem isIrreducible_of_even (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsIrreducible := by
  intro T hT
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  have hinv := hj.apply_mem_range hc
  obtain ⟨z, w, h⟩ := exists_apply_eq_smul_add_smul_parity hc hP hPc (k := j) (l := j) (T := T)
    hinv fun I f hf g hg ξ ↦ by
      have hTa := Set.mem_centralizer_iff.mp hT _
        (Set.mem_iUnion.mpr ⟨I, hA I ▸ generator_mem_evenAlgebra c j hf hg⟩)
      exact (congrArg j (DFunLike.congr_fun hTa ξ)).symm.trans
        (apply_adjoint_generator hinv f g (T ξ))
  refine ⟨z + w, ContinuousLinearMap.ext fun ξ ↦ j.injective ?_⟩
  rw [h, (hc.mem_range_iff hj hP hPc _).1.mp ⟨ξ, rfl⟩, ← add_smul]
  exact map_smul j (z + w) ξ

end sector

/-- The odd part of the real free fermion is an irreducible covariant sector of every net of the
even algebras of the arcs, with spin `1 / 2`. `R` are the restrictions of the second quantised
rotations to the even part. The rotations of the sector are the strip unitaries of its heat, whose
eigenvalues are `exp (-∑ n ∈ S, (n + 1/2))` for the finite sets `S` with an odd number of elements.
On the generators the representation is the restriction of the products of two fields.
`module: majorana-odd-sector.sector` -/
theorem exists_isCovariantSector_majoranaOdd {F H K : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {R : ℝ → unitary (H →L[ℂ] H)}
    (hR : ∀ (x : ℝ) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ n : ℕ, r (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ ξ, j ((R x : H →L[ℂ] H) ξ) = W (j ξ)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K)
      (b : HilbertBasis {S : Finset ℕ // ¬ Even S.card} ℂ K),
      A.IsCovariantSector R π U X (1 / 2) ∧
      (∀ x : ℝ, (U x : K →L[ℂ] K) = stripUnitary X (2 * Real.pi * x)) ∧
      (∀ S, X (b S) = (Real.exp (-∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)) := by
  obtain ⟨r, W, U, b, hr, himage, hWΩ, hWc, hU, hadd, hcont, hturn, hUb⟩ :=
    hj.exists_odd_rotations hc hj₁
  obtain ⟨π, hfam, hloc, hgen, hcov⟩ := hj.exists_charged_family hc hj₁ majoranaSpace_mono_arc hA
    exists_norm_eq_one_orthogonal
  obtain ⟨U', X, hUU', hX, hXb⟩ := exists_odd_heat b hUb
  -- `U'` is `U` times a character
  have hU' (x : ℝ) : (U' x : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * ((-(1 / 2) : ℝ) * x) * Complex.I) • (U x : K →L[ℂ] K) := by
    rw [hUU', smul_smul, ← Complex.exp_add, show 2 * (Real.pi : ℂ) * ((-(1 / 2) : ℝ) * x) *
      Complex.I + 2 * Real.pi * ((1 / 2 : ℝ) * x) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
  have hsector : A.IsCovariantSector R π U' X 0 :=
    { nontrivial := ⟨b ⟨{0}, by simp⟩, 0, b.orthonormal.ne_zero _⟩
      family := hfam
      localisable := hloc
      irreducible := fun T hT ↦ by
        obtain ⟨z, hz⟩ := exists_apply_eq_smul_odd hc hj hj₁ hgen (l := j₁) (T := T)
          fun I f hf g hg x ↦ (congrArg j₁ (DFunLike.congr_fun
            (hT I _ (hA I ▸ generator_mem_evenAlgebra c j hf hg)).eq x)).trans
              (hgen I f hf g hg (T x))
        exact ⟨z, ContinuousLinearMap.ext fun ξ ↦
          j₁.injective ((hz ξ).trans (map_smul j₁ z ξ).symm)⟩
      map_add := fun x y ↦ by
        ext1
        rw [Submonoid.coe_mul, hU', hU', hU', hadd, Submonoid.coe_mul, smul_mul_smul_comm,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      continuous := fun ξ ↦ by
        simp only [hU', smul_apply]
        exact Continuous.smul (by fun_prop) (hcont ξ)
      turn := by
        rw [hU', hturn, show 2 * (Real.pi : ℂ) * ((-(1 / 2) : ℝ) * (1 : ℝ)) * Complex.I =
          -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp
      covariant := fun x I a ha ↦ by
        have h := hcov (r x) (W x) (R x) (U x) (hWc x) (hR x _ _ (hr x) (hWΩ x) (hWc x)) (hU x) I _
          (himage x I) a ha
        rw [← h, hUU', star_smul, smul_mul_assoc, smul_mul_smul_comm, Complex.star_def,
          Complex.mul_conj', show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) * x) * Complex.I =
            ((2 * Real.pi * (1 / 2 * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
        simp
      nonneg := hX.nonneg
      le_one := hX.le_one
      injective := hX.injective
      extendedTraceNorm_rpow_ne_top := hX.extendedTraceNorm_rpow_ne_top
      rotation_comp := hX.rotation_comp }
  have hshift := hsector.shift (c := 1 / 2) (by norm_num) hUU'
  rw [zero_add] at hshift
  have hXb' (S : {S : Finset ℕ // ¬ Even S.card}) :
      (((Real.exp (-(1 / 2)) : ℝ) : ℂ) • X) (b S) =
        (Real.exp (-∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) : ℂ) • b S := by
    rw [smul_apply, hXb, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  refine ⟨π, U, _, b, hshift, fun x ↦ b.ext_clm fun S ↦ ?_, hXb', hgen⟩
  rw [hUb, stripUnitary_apply_of_apply_eq_smul _ hshift.nonneg hshift.le_one hshift.injective _
    (Real.exp_pos _) _ (hXb' S), Real.log_exp, Complex.ofReal_neg, mul_neg, neg_neg]

/-- No bounded operator other than zero intertwines the odd part of the real free fermion with the
even part, as representations of the even algebras of the arcs.
`module: majorana-odd-sector.intertwiner` -/
theorem eq_zero_of_intertwines_majoranaOdd {F H K : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)))
    {T : K →L[ℂ] H}
    (hT : ∀ I : ProperArc, ∀ a ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))),
      T ∘L π I a = a ∘L T) : T = 0 := by
  obtain ⟨z, hz⟩ := exists_apply_eq_smul_odd hc hj hj₁ hπ (l := j) (T := T) fun I f hf g hg x ↦
    (congrArg j (DFunLike.congr_fun (hT I _ (generator_mem_evenAlgebra c j hf hg)) x)).trans
      (apply_adjoint_generator (hj.apply_mem_range hc) f g (T x))
  -- `j (T ξ)` lies in the even and in the odd part
  refine ContinuousLinearMap.ext fun ξ ↦ j.injective ?_
  have hξ : j₁ ξ ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨ξ, rfl⟩
  have h : inner ℂ (j (T ξ)) (j (T ξ)) = 0 := by
    conv_lhs => rw [hz ξ, ← hz ξ]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self j.toLinearMap (T ξ))
      ((hz ξ).symm ▸ Submodule.smul_mem _ z hξ)
  exact (inner_self_eq_zero.mp h).trans (map_zero j).symm

/-- The two sectors of the net of the even part, from the net itself: the hypothesis `hnet` is the
conclusion of `module: majorana-completely-rational.net`. -/
private theorem exists_two_sectors_of_net {F H K : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    (hnet : ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧
      (∀ (θ : ℝ) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ n : ℕ, r (lp.single 2 n 1) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
          ∀ x, j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x)) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant) :
    ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
      (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ ∧
      A.toCircleNet.IsCovariantSector (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) (fun _ a ↦ a)
        (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ 0 ∧
      A.toCircleNet.IsCovariantSector (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) π U X (1 / 2) ∧
      (∀ x : ℝ, (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H) =
        stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ x : ℝ, (U x : K →L[ℂ] K) = stripUnitary X (2 * Real.pi * x)) ∧
      ∀ T : K →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π I a = a ∘L T) → T = 0 := by
  obtain ⟨A, X₀, hA, -, hrot, hrat, hstrip, -⟩ := hnet
  obtain ⟨π, U, X, -, hsec, hU, -, hπ⟩ := exists_isCovariantSector_majoranaOdd hc hj hj₁
    (A := A.toCircleNet) hA (R := fun x ↦ A.U (mobiusRot (2 * Real.pi * x)))
    fun x r W hr ↦ hrot (2 * Real.pi * x) r W (by simpa using hr)
  exact ⟨A, X₀, π, U, X, hA, hrat, CircleNet.isCovariantSector_vacuum
    (isIrreducible_of_even hc hj hA) hrat.rotation hrat.dynamics, hsec, fun x ↦ hstrip _, hU,
    fun T hT ↦ eq_zero_of_intertwines_majoranaOdd hc hj hj₁ hπ fun I a ha ↦ hT I a (hA I ▸ ha)⟩

/-- The even part of the real free fermion is a completely rational vacuum net with two irreducible
covariant sectors: the vacuum with spin `0` and the odd part with spin `1 / 2`. In both the
rotations are the strip unitaries of the heat, in the same normalisation. No bounded operator other
than zero intertwines the two. `module: majorana-odd-sector.two_sectors` -/
theorem exists_isCovariantSector_vacuum_majoranaOdd {F H K : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
      (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ ∧
      A.toCircleNet.IsCovariantSector (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) (fun _ a ↦ a)
        (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ 0 ∧
      A.toCircleNet.IsCovariantSector (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) π U X (1 / 2) ∧
      (∀ x : ℝ, (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H) =
        stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ x : ℝ, (U x : K →L[ℂ] K) = stripUnitary X (2 * Real.pi * x)) ∧
      ∀ T : K →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π I a = a ∘L T) → T = 0 :=
  exists_two_sectors_of_net hc hj hj₁ (exists_isCompletelyRationalVacuumNet_majorana hc hj)

end CftAnyons
