/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Results.Nets.LocalisedOddSector.ArcCommutant
public import CftAnyons.Results.Nets.LocalisedOddSector.ChargedFamily
public import CftAnyons.Results.Nets.LocalisedOddSector.OddRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.OddPartRules
import CftAnyons.Results.Nets.LocalisedOddSector.Weights

/-!
# The odd part of a fermionic standard localisation is a Möbius covariant sector

Let `V` be a fermionic standard localisation of the one-particle space `h` on the circle, `(c, Ω)` a
Fock representation of `h`, `j : H → F` an even part and `j₁ : K → F` an isometry onto the odd part.
The even algebras of the spaces of the arcs are a net on `H`. The restrictions of the products of
two fields to the odd part are an irreducible sector of this net, and no bounded operator other than
zero intertwines it with the vacuum. If the Möbius group acts on `h` by a representation `u` of
`SL(2, ℝ)` with `u (-1) = -1`, then the second quantisation of `u` makes the sector Möbius
covariant. Its conformal weight is the least one-particle energy.

## Main results

* `CftAnyons.IsFermionicLocalisation.exists_eq_smul_add_smul_parity`: the commutant of the products
  of two fields localised in one arc.
* `CftAnyons.IsEvenPart.exists_charged_family`: the representations of the algebras of the arcs on
  the odd part.
* `CftAnyons.IsFermionicLocalisation.exists_isMobiusSector_odd`: the sector, its heat and its
  weight.
* `CftAnyons.IsFermionicLocalisation.eq_zero_of_intertwines_odd`: there is no intertwiner to the
  vacuum.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

open mobiusCover

/-- An operator that commutes with the products of two fields localised in one arc, for every
proper arc, is a combination of the identity and the parity.
`module: localised-odd-sector.commutant` -/
theorem IsFermionicLocalisation.exists_eq_smul_add_smul_parity {h F : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h] [Nontrivial h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {S : F →L[ℂ] F}
    (hS : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, Commute S (c f * c g)) :
    ∃ z w : ℂ, S = z • 1 + w • P :=
  hc.exists_eq_smul_add_smul_parity hP hPc (hV.commute_field_mul_field_of_arcs hc hS)

private theorem adjoint_apply_self {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (k : K →ₗᵢ[ℂ] F) (ξ : K) : adjoint k.toContinuousLinearMap (k ξ) = ξ :=
  DFunLike.congr_fun (k.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp k.norm_map) ξ

/-- Let the range of `k` be invariant under the products of two fields. An operator that intertwines
the products of two fields localised in one arc, for every proper arc, on the ranges of `k` and `l`
is a combination of the identity and the parity. This is the argument of
`module: localised-odd-sector.commutant` for the subspaces of one parity. -/
theorem IsFermionicLocalisation.exists_apply_eq_smul_add_smul_parity {h F K H : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h] [Nontrivial h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {k : K →ₗᵢ[ℂ] F} {l : H →ₗᵢ[ℂ] F}
    (hk : ∀ f g ξ, c f (c g (k ξ)) ∈ Set.range k) {T : K →L[ℂ] H}
    (hT : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ ξ,
        l (T (adjoint k.toContinuousLinearMap (c f (c g (k ξ))))) = c f (c g (l (T ξ)))) :
    ∃ z w : ℂ, ∀ ξ, l (T ξ) = z • k ξ + w • P (k ξ) := by
  -- the products commute with the projection onto the range of `k`
  have hred (f g : h) (y : F) :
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
  obtain ⟨z, w, h⟩ := hV.exists_eq_smul_add_smul_parity hc hP hPc
    (S := l.toContinuousLinearMap ∘L T ∘L adjoint k.toContinuousLinearMap) fun I f hf g hg ↦
      ContinuousLinearMap.ext fun y ↦
        (congrArg (fun x ↦ l (T x)) (hred f g y)).trans (hT I f hf g hg _)
  refine ⟨z, w, fun ξ ↦ ?_⟩
  have := DFunLike.congr_fun h (k ξ)
  change l (T (adjoint k.toContinuousLinearMap (k ξ))) = _ at this
  rwa [adjoint_apply_self] at this

/-- An operator out of the odd part that intertwines the represented products of two fields with
the products on the range of `l` is a multiple of `j₁`, as a map into `F`. This gives the
irreducibility in `module: localised-odd-sector.sector`, and
`module: localised-odd-sector.intertwiner`. -/
theorem IsFermionicLocalisation.exists_apply_eq_smul_odd {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h] [Nontrivial h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {l : E →ₗᵢ[ℂ] F}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)))
    {T : K →L[ℂ] E} (hT : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
        l (T (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x)) =
          c f (c g (l (T x)))) : ∃ z : ℂ, ∀ ξ, l (T ξ) = z • j₁ ξ := by
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  obtain ⟨z, w, h⟩ := hV.exists_apply_eq_smul_add_smul_parity hc hP hPc (k := j₁) (l := l) (T := T)
    (fun f g ξ ↦ (hj.apply_mem_range_of_orthogonal hc hj₁ f g ξ).1) fun I f hf g hg ξ ↦ by
      rw [← hT I f hf g hg, ← hπ I f hf g hg, adjoint_apply_self]
  refine ⟨z - w, fun ξ ↦ ?_⟩
  have hξ : j₁ ξ ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨ξ, rfl⟩
  rw [h, (hc.mem_range_iff hj hP hPc _).2.mp hξ, smul_neg, sub_smul, sub_eq_add_neg]

/-- The odd part of a fermionic standard localisation `V` is a Möbius covariant sector of every
local Möbius-covariant net whose algebras are the even algebras of the spaces of the arcs. Here `u`
is a strongly continuous representation of `SL(2, ℝ)` on the one-particle space with `u (-1) = -1`
that moves the spaces of `V` like the points, and the rotations are diagonal in the Hilbert basis
`e` with the energies `E k ≥ 0`. The partition function of the finite sets of modes is finite, and
the representation of the net is the restriction of the second quantisation of `u`. The
representation `T` of the universal covering group on `K` is the second quantisation of `u` on the
odd part. It is diagonal in a Hilbert basis indexed by the finite sets with an odd number of
elements, and its conformal weight is the least one-particle energy `E k₀`. On the generators `π` is
the restriction of the products of two fields. `module: localised-odd-sector.sector` -/
theorem IsFermionicLocalisation.exists_isMobiusSector_odd {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    (hneg : (u (-1) : h →L[ℂ] h) = -1)
    (hcont : ∀ x, Continuous fun g ↦ (u g : h →L[ℂ] h) x)
    (hu : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : h),
      (u g : h →L[ℂ] h) x ∈
        V ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔ x ∈ V S)
    {κ : Type*} (e : HilbertBasis κ ℂ h) {E : κ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hrot : ∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ k, (u g : h →L[ℂ] h) (e k) = Complex.exp (E k * θ * Complex.I) • e k)
    (hheat : ∀ t : ℝ, 0 < t → Summable fun S : Finset κ ↦ Real.exp (-(t * ∑ k ∈ S, E k)))
    {k₀ : κ} (hk₀ : ∀ k, E k₀ ≤ E k)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H} (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    (hU : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
      W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
        ∀ x, j ((A.U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
          W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (T : mobiusCover →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset κ // ¬ Even S.card} ℂ K),
      A.IsMobiusSector π T ∧ HasTraceClassHeat T ∧ HasConformalWeight T (E k₀) ∧
      (∀ (x : ℝ) (S : {S : Finset κ // ¬ Even S.card}), (T (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * (∑ k ∈ S.1, E k : ℝ) * x * Complex.I) • b S) ∧
      ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
        j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
          c f (c g (j₁ x)) := by
  have : Nontrivial h := ⟨e k₀, 0, e.orthonormal.ne_zero k₀⟩
  obtain ⟨W, T, b, hWΩ, hWc, hT, hTc, hTb⟩ :=
    hj.exists_odd_secondQuantisation hc hj₁ e u hcont hneg Commute.neg_one_left
  obtain ⟨π, hfam, hloc, hgen, hcov⟩ := hj.exists_charged_family hc hj₁ (A := A.toCircleNet)
    (V := fun I ↦ V I) (fun I J hIJ ↦ hV.mono (S := (I : Set (OnePoint ℝ))) (T := J)
      (by rw [Set.sdiff_eq_empty.mpr hIJ]; exact Set.finite_empty)) hA
    hV.exists_norm_eq_one_orthogonal
  -- the representation of the covering group is the pullback of `T`
  let m : mobiusCover →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    (MonoidHom.fst _ _).comp mobiusCover.subtype
  have hm : Continuous m := by
    have hd : Continuous fun p : mobiusCover ↦ (m p, (p.1.2 : CircleDeg1Lift) 0) :=
      continuous_induced_dom
    have h₁ := continuous_fst.comp hd
    exact h₁
  have hb (x : ℝ) (S : {S : Finset κ // ¬ Even S.card}) :
      ((T.comp m) (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * (∑ k ∈ S.1, E k : ℝ) * x * Complex.I) • b S := by
    refine (hTb (m (rot x)) _ (hrot (2 * Real.pi * x) (m (rot x))
      (by rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]; rfl)) S).trans ?_
    rw [← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hle (S : {S : Finset κ // ¬ Even S.card}) : E k₀ ≤ ∑ k ∈ S.1, E k := by
    obtain ⟨k, hk⟩ : S.1.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ S.2 (by simp [h])
    exact (hk₀ k).trans (Finset.single_le_sum (fun k _ ↦ hE k) hk)
  have hweight {a : ℝ} (ha : coverWeightSpace (T.comp m) a ≠ ⊥) : E k₀ ≤ a := by
    obtain ⟨S, rfl⟩ := (coverWeightSpace_ne_bot_iff hb).mp ha
    exact hle S
  refine ⟨π, T.comp m, b,
    { nontrivial := ⟨b ⟨{k₀}, by simp⟩, 0, b.orthonormal.ne_zero _⟩
      family := hfam
      localisable := hloc
      irreducible := fun S hS ↦ ?_
      continuous := fun ξ ↦ (hTc ξ).comp hm
      covariant := fun p I a ha ↦ hcov (u (m p)) (W (m p)) (A.U (toMobius p)) (T (m p)) (hWc _)
        (hU (m p) _ (hWΩ _) (hWc _)) (hT _) I (toMobius p • I) ?_ a ha
      positiveEnergy := fun a ha ↦ by_contra fun h ↦ ((hE k₀).trans (hweight h)).not_gt ha },
    hasTraceClassHeat_of_hilbertBasis hb fun t ht ↦
      (hheat t ht).comp_injective Subtype.val_injective,
    ⟨(coverWeightSpace_ne_bot_iff hb).mpr ⟨⟨{k₀}, by simp⟩, by simp⟩, fun a ha ↦ hweight ha⟩,
    hb, hgen⟩
  · obtain ⟨z, hz⟩ := hV.exists_apply_eq_smul_odd hc hj hj₁ hgen (l := j₁) (T := S)
      fun I f hf g hg x ↦ (congrArg j₁ (DFunLike.congr_fun
        (hS I _ (hA I ▸ generator_mem_evenAlgebra c j hf hg)).eq x)).trans (hgen I f hf g hg (S x))
    exact ⟨z, ContinuousLinearMap.ext fun ξ ↦ j₁.injective ((hz ξ).trans (map_smul j₁ z ξ).symm)⟩
  · -- `u (m p)` maps the space of `I` onto the space of the moved arc
    rw [coe_mobius_smul_arc]
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun y hy ↦ (hu (m p) _ y).mpr hy)
      fun y hy ↦ ?_
    obtain ⟨y, rfl⟩ := (Unitary.linearIsometryEquiv (u (m p))).surjective y
    exact ⟨y, (hu (m p) _ y).mp hy, rfl⟩

/-- No bounded operator other than zero intertwines the odd part of a fermionic standard
localisation with the even part, as representations of the even algebras of the arcs.
`module: localised-odd-sector.intertwiner` -/
theorem IsFermionicLocalisation.eq_zero_of_intertwines_odd {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h] [Nontrivial h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
      j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
        c f (c g (j₁ x)))
    {T : K →L[ℂ] H} (hT : ∀ I : ProperArc, ∀ a ∈ evenAlgebra c j (V I), T ∘L π I a = a ∘L T) :
    T = 0 := by
  obtain ⟨z, hz⟩ := hV.exists_apply_eq_smul_odd hc hj hj₁ hπ (l := j) (T := T) fun I f hf g hg x ↦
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

end CftAnyons
