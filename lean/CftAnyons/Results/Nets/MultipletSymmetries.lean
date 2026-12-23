/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.RotationWeightSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
import CftAnyons.ForMathlib.PiLpCopies
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.HeatWeightSpaces
import CftAnyons.Results.Nets.LocalisedEvenCovariance
import CftAnyons.Results.Nets.LocalisedEvenDuality
import CftAnyons.Results.Nets.LocalisedEvenIndex
import CftAnyons.Results.Nets.LocalisedEvenNet
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MobiusDiffeo
import CftAnyons.Results.Nets.MultipletCompletelyRational.Energies
import CftAnyons.Results.Nets.MultipletDiffeos

/-!
# Finite groups of orthogonal matrices act on the even net of n real free fermions

Module `multiplet-symmetries`. A real orthogonal matrix `M` mixes the components of the one-particle
space of the real free fermions indexed by a finite set `ι`. This is a unitary that preserves the
localised spaces, because these are real subspaces with the same condition on every component. Its
second quantisation fixes the vacuum and restricts to a unitary of the even part.

* The group `SL(2, ℝ)` and the circle diffeomorphisms act by one map in every component, up to
  signs, so they commute with `M`.
* So the restriction of the second quantisation of `M` commutes with the Möbius representation of
  the net of the even part. With the implementer of a diffeomorphism it commutes up to a phase, by
  the irreducibility of the Fock representation.

The matrices `M` and `-M` have the same restriction to the even part. So the group `G` of the result
is the image of the given group of matrices and can be smaller.

## Main result

* `CftAnyons.exists_orthogonal_symmetries_multiplet`: the net, its properties and the group.
-/

@[expose] public section

universe w

namespace CftAnyons

section quantisation

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- An operator that implements the same map of the one-particle space as a unitary is a multiple of
it. -/
private theorem exists_eq_smul_of_implements (hc : IsFockRep c Ω) {R : h → h} {S : F →L[ℂ] F}
    {T : unitary (F →L[ℂ] F)} (hS : ∀ f, S * c f = c (R f) * S)
    (hT : ∀ f, (T : F →L[ℂ] F) * c f = c (R f) * T) : ∃ z : ℂ, S = z • (T : F →L[ℂ] F) := by
  let T' : F →L[ℂ] F := (star T : unitary (F →L[ℂ] F))
  have h₁ : T' * T = 1 := Unitary.coe_star_mul_self T
  have h₂ : (T : F →L[ℂ] F) * T' = 1 := Unitary.coe_mul_star_self T
  obtain ⟨z, hz⟩ := hc.eq_smul_one (T := T' * S) fun f ↦ by
    have h : T' * c (R f) = c f * T' := by
      rw [← mul_one (c (R f)), ← h₂, ← mul_assoc (c (R f)), ← hT, ← mul_assoc, ← mul_assoc, h₁,
        one_mul]
    rw [commute_iff_eq, mul_assoc, hS, ← mul_assoc, h, mul_assoc]
  exact ⟨z, by rw [← one_mul S, ← h₂, mul_assoc, hz, mul_smul_comm, mul_one]⟩

variable [CompleteSpace h]

/-- The second quantisation `Γ r` of a unitary `r` restricts to a unitary `v r` of the even part,
and `v` is a homomorphism. -/
private theorem exists_even_quantisation (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ (Γ : unitary (h →L[ℂ] h) →* unitary (F →L[ℂ] F))
      (v : unitary (h →L[ℂ] h) →* unitary (H →L[ℂ] H)),
      (∀ r, (Γ r : F →L[ℂ] F) Ω = Ω) ∧
      (∀ r f, (Γ r : F →L[ℂ] F) * c f = c ((r : h →L[ℂ] h) f) * (Γ r : F →L[ℂ] F)) ∧
      ∀ r x, j ((v r : H →L[ℂ] H) x) = (Γ r : F →L[ℂ] F) (j x) := by
  obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{_, _, 0} hc
  choose v hv using fun r : unitary (h →L[ℂ] h) ↦ (hj.existsUnique_linearIsometry hj
    (Unitary.linearIsometryEquiv r).toLinearIsometry
    (U := (Unitary.linearIsometryEquiv (Γ r)).toLinearIsometry) (hΓ r).1
    fun f x ↦ DFunLike.congr_fun ((hΓ r).2 f) x).exists
  have hv' (r : unitary (h →L[ℂ] h)) (x : H) : j (v r x) = (Γ r : F →L[ℂ] F) (j x) := hv r x
  have hone (x : H) : v 1 x = x := j.injective (by simp [hv'])
  have hmul (r s : unitary (h →L[ℂ] h)) (x : H) : v (r * s) x = v r (v s x) :=
    j.injective (by simp [hv'])
  let v' : unitary (h →L[ℂ] h) →* (H ≃ₗᵢ[ℂ] H) :=
    { toFun r := .ofSurjective (v r) fun x ↦
        ⟨v r⁻¹ x, by rw [← hmul, mul_inv_cancel, hone]⟩
      map_one' := by ext x; exact hone x
      map_mul' r s := by ext x; exact hmul r s x }
  exact ⟨Γ, Unitary.linearIsometryEquiv.symm.toMonoidHom.comp v', fun r ↦ (hΓ r).1,
    fun r ↦ (hΓ r).2, hv'⟩

variable {Γ : unitary (h →L[ℂ] h) →* unitary (F →L[ℂ] F)}
  {v : unitary (h →L[ℂ] h) →* unitary (H →L[ℂ] H)}
  (hΓ : ∀ r f, (Γ r : F →L[ℂ] F) * c f = c ((r : h →L[ℂ] h) f) * (Γ r : F →L[ℂ] F))
  (hv : ∀ r x, j ((v r : H →L[ℂ] H) x) = (Γ r : F →L[ℂ] F) (j x))

include hΓ hv

/-- If the map `R` of the one-particle space commutes with the unitary `r`, then the restrictions to
the even part of an implementer of `R` and of the second quantisation of `r` commute up to a
phase. -/
private theorem exists_phase_of_comm (hc : IsFockRep c Ω) {r : unitary (h →L[ℂ] h)} {R : h → h}
    (hR : ∀ f, R ((r : h →L[ℂ] h) f) = (r : h →L[ℂ] h) (R f)) {W : F ≃ₗᵢ[ℂ] F}
    (hW : ∀ f x, W (c f x) = c (R f) (W x)) {U : unitary (H →L[ℂ] H)}
    (hU : ∀ x, j ((U : H →L[ℂ] H) x) = W (j x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (v r : H →L[ℂ] H) * (U : H →L[ℂ] H) = z • ((U : H →L[ℂ] H) * (v r : H →L[ℂ] H)) := by
  let T : unitary (F →L[ℂ] F) := Unitary.linearIsometryEquiv.symm W
  have hT (f : h) : (T : F →L[ℂ] F) * c f = c (R f) * T := ContinuousLinearMap.ext (hW f)
  obtain ⟨z, hz⟩ := exists_eq_smul_of_implements hc (R := fun f ↦ (r : h →L[ℂ] h) (R f))
    (S := (Γ r * T : unitary (F →L[ℂ] F))) (T := T * Γ r)
    (fun f ↦ by rw [Submonoid.coe_mul, mul_assoc, hT, ← mul_assoc, hΓ, mul_assoc])
    fun f ↦ by rw [Submonoid.coe_mul, mul_assoc, hΓ, ← mul_assoc, hT, hR, mul_assoc]
  refine ⟨z, ?_, ContinuousLinearMap.ext fun x ↦ j.injective ?_⟩
  · have h₁ (S : unitary (F →L[ℂ] F)) : ‖(S : F →L[ℂ] F) Ω‖ = 1 :=
      ((Unitary.linearIsometryEquiv S).norm_map Ω).trans hc.norm_vacuum
    have h := congr(‖$hz Ω‖)
    rw [smul_apply, norm_smul, h₁, h₁, mul_one] at h
    exact h.symm
  · change j ((v r : H →L[ℂ] H) ((U : H →L[ℂ] H) x)) =
      j (z • (U : H →L[ℂ] H) ((v r : H →L[ℂ] H) x))
    rw [hv, hU, map_smul, hU, hv]
    exact DFunLike.congr_fun hz (j x)

/-- A group of unitaries of the one-particle space that preserve the localised spaces and commute
with the representation `u` of `SL(2, ℝ)` gives a symmetry group of the net of the even part, if the
Möbius representation of the net is the second quantisation of `u`. -/
private theorem isSymmetryGroup_map (hc : IsFockRep c Ω) (hΩ : ∀ r, (Γ r : F →L[ℂ] F) Ω = Ω)
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h)} {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I)) (hvac : j A.vacuum = Ω)
    (hU : ∀ (s : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
      W Ω = Ω → (∀ f, W * c f = c ((u s : h →L[ℂ] h) f) * W) →
        ∀ x, j ((A.U (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
          W (j x))
    {G : Subgroup (unitary (h →L[ℂ] h))}
    (hV : ∀ r ∈ G, ∀ (I : ProperArc), ∀ f ∈ V I, (r : h →L[ℂ] h) f ∈ V I)
    (hu : ∀ r ∈ G, ∀ s, Commute r (u s)) : A.IsSymmetryGroup (G.map v) where
  vacuum := by
    rintro _ ⟨r, -, rfl⟩
    exact j.injective (by rw [hv, hvac, hΩ])
  conj_mem := by
    rintro _ ⟨r, hr, rfl⟩ I a ha
    rw [hA] at ha ⊢
    have h := (image_evenAlgebra (Unitary.linearIsometryEquiv (Γ r))
      (fun f x ↦ DFunLike.congr_fun (hΓ r f) x) (Unitary.linearIsometryEquiv (v r)) (hv r)
      (V I : Set h)).subset ⟨a, ha, rfl⟩
    refine evenAlgebra_mono hc j ?_ h
    rintro _ ⟨f, hf, rfl⟩
    exact subset_closure (Submodule.subset_span (hV r hr I f hf))
  commute := by
    rintro _ ⟨r, hr, rfl⟩ m
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective m
    have hs := hU s (Γ (u s)) (hΩ _) (hΓ _)
    refine ContinuousLinearMap.ext fun x ↦ j.injective ?_
    change j ((v r : H →L[ℂ] H) ((A.U _ : H →L[ℂ] H) x)) =
      j ((A.U _ : H →L[ℂ] H) ((v r : H →L[ℂ] H) x))
    rw [hv, hs, hs, hv]
    exact congr(($((hu r hr s).map Γ) : F →L[ℂ] F) (j x))

end quantisation

/-- If the rotations of a net are diagonal in a Hilbert basis with the energies of the even sets of
modes, then the vacuum is unique and the rotations have trace-class heat. -/
private theorem hasUniqueVacuum_and_heat {ι H : Type*} [Finite ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : LocalMobiusNet H}
    (b : HilbertBasis {S : Finset (ℕ × ι) // Even S.card} ℂ H) (hb : b ⟨∅, by simp⟩ = A.vacuum)
    (hU : ∀ (θ : ℝ) (S : {S : Finset (ℕ × ι) // Even S.card}),
      (A.U (mobiusRot θ) : H →L[ℂ] H) (b S) =
        Complex.exp (θ * (∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S) :
    A.HasUniqueVacuum ∧ HasTraceClassRotationHeat A.U := by
  obtain ⟨X, -, hX, ht⟩ := exists_heat_of_hilbertBasis b ⟨∅, by simp⟩
    (fun S ↦ ∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2)) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun S ↦ ⟨fun h ↦ by_contra fun hS ↦ (Finset.sum_pos (fun _ _ ↦ by positivity)
      (Finset.nonempty_iff_ne_empty.mpr fun h₀ ↦ hS (Subtype.ext h₀))).ne' h,
      by rintro rfl; simp⟩)
    (fun _ ht ↦ (summable_exp_neg_sum_half_integer_multiplet ι ht).comp_injective
      Subtype.val_injective) (fun θ ↦ A.U (mobiusRot θ)) hU
  rw [hb] at hX
  exact ⟨LocalMobiusNet.hasUniqueVacuum_of_netDynamics hX ht, hX.hasTraceClassRotationHeat ht⟩

/-- **Finite groups of orthogonal matrices act on the even net of n real free fermions.** The net of
the even part of the real free fermions indexed by `ι` has a unique vacuum, is completely rational
and Haag dual, and its rotations have trace-class heat. A finite group `O` of real orthogonal
matrices, which mix the fermions, gives the finite symmetry group `G` of the restrictions to the
even part of the second quantisations of its members. The net is diffeomorphism covariant with
implementers that commute with the members of `G` up to phases. The group `G` is the image of `O`,
not a copy: `M` and `-M` have the same restriction. `module: multiplet-symmetries.exists` -/
theorem exists_orthogonal_symmetries_multiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H))),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      j A.vacuum = Ω ∧
      A.HasUniqueVacuum ∧ A.IsCompletelyRational ∧ HasTraceClassRotationHeat A.U ∧
      A.toCircleNet.IsHaagDual ∧ (∀ I, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) ∧
      Finite G ∧ A.IsSymmetryGroup G ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      A.IsDiffeomorphismCovariantWith G := by
  obtain ⟨u, R, hneg, hcont, huV, hrot, hRV, hRmul, hRloc, hRsum, hRfam, hRu, hRQ⟩ :=
    exists_multiplet_symmetries ι
  obtain ⟨e, he⟩ := exists_hilbertBasis_multiplet ι
  have hV := isFermionicLocalisation_majoranaMultipletSpace ι
  have : Nontrivial (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨_, _, e.orthonormal.ne_zero (0, Classical.arbitrary ι)⟩
  -- the net
  obtain ⟨A, b, hA, hΩ, hb, hU, hW⟩ := hV.exists_localMobiusNet u hneg hcont huV e
    (E := fun k ↦ (k.1 : ℝ) + 1 / 2) (fun _ ↦ by positivity)
    (fun θ g hg k ↦ by simpa [he] using hrot θ g hg k.1 k.2) hc hj
  obtain ⟨hvac, hheat⟩ := hasUniqueVacuum_and_heat b hb hU
  have hsplit (I J : ProperArc) (hJ : J.CompactlyInside I) :
      ∃ T : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ]
          WithLp 2 ((PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ×
            PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ x ∈ majoranaMultipletSpace ι I.compl, T x = WithLp.toLp 2 (x, 0)) ∧
        (∀ x ∈ majoranaMultipletSpace ι J, T x = WithLp.toLp 2 (0, x)) ∧
        Summable fun k ↦ ‖T (e k) + Complex.I • T (Complex.I • e k)‖ ^ 2 :=
    (exists_split_rotation_multiplet ι hJ).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2 _ e⟩
  -- the matrices on the one-particle space
  obtain ⟨r, hr'⟩ := Matrix.exists_monoidHom_orthogonalGroup_piLp ℂ ι (lp (fun _ : ℕ ↦ ℂ) 2)
  have hr (M x i) : (r M).val x i = ∑ k, (M.val i k : ℂ) • x k := hr' M x i
  have hrV (M) (S : Set (OnePoint ℝ)) (f) (hf : f ∈ majoranaMultipletSpace ι S) :
      (r M).val f ∈ majoranaMultipletSpace ι S := fun i ↦ by
    rw [hr]
    exact sum_mem fun k _ ↦ (majoranaSpace S).smul_mem (M.val i k) (hf k)
  have hrR (M) (g : circleDiffeoGroup) (x) : R g ((r M).val x) = (r M).val (R g x) := by
    obtain ⟨Q, hQ⟩ := hRQ g
    refine PiLp.ext fun i ↦ ?_
    simp only [hQ, hr, map_sum, Complex.coe_smul]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul Q (M.val i k) (x k)
  have hru (M) (s : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Commute (r M) (u s) := by
    obtain ⟨g, hg⟩ := exists_circleDiffeo_eq_mobius
      (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
    obtain ⟨σ, hσ⟩ := hRu g s hg
    have hσ' (x) : (u s).val x = σ • R g x := by
      obtain rfl | rfl := Int.units_eq_one_or σ <;> simp [hσ]
    refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    change (r M).val ((u s).val x) = (u s).val ((r M).val x)
    rw [hσ', hσ', hrR]
    obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
  -- the unitaries on the even part
  obtain ⟨Γ, v, hΓΩ, hΓ, hv⟩ := exists_even_quantisation hc hj
  obtain ⟨Y, ⟨hY₁, hY₂, hY₃, hY₄⟩, hYW⟩ := hV.exists_diffeomorphism_implementers u e R hRV hRmul
    hRloc (fun g ↦ hRsum g _ e) (fun n S Φ d h₁ h₂ ↦ (hRfam n S Φ d h₁ h₂).imp id fun h ↦ h _ e)
    hRu hc hj hA hW
  refine ⟨A, (O.map r).map v, hA, hΩ, hvac,
    ⟨hV.isStronglyAdditive u huV hc hj hA, hV.hasSplitProperty e hsplit hc hj hA,
      CircleNet.HasFiniteTwoIntervalIndex.hasFiniteIndexPair fun I₁ I₂ h₁ h₂ h₁₂ ↦ ?_⟩,
    hheat, hV.isHaagDual hc hj hA, fun I ↦ ?_, ?_, ?_, fun w ↦ ⟨?_, ?_⟩,
    Y, hY₁, hY₂, hY₃, hY₄, ?_⟩
  · obtain ⟨E, hE, hle⟩ := hV.exists_isNormalExpectation_twoArcDual (A := A.toCircleNet) u huV e
      hsplit hc hj hA h₁ h₂ h₁₂
    exact ⟨E, hE, 4⁻¹, by norm_num, hle⟩
  · obtain ⟨a, ha, a', -, haa'⟩ := hV.exists_not_commute hc hj I
    refine ⟨a, hA I ▸ ha, ?_⟩
    rintro z rfl
    exact haa' ((Commute.one_left a').smul_left z)
  · exact (((Set.toFinite (O : Set (Matrix.orthogonalGroup ι ℝ))).image r).image v).to_subtype
  · refine isSymmetryGroup_map hΓ hv hc hΓΩ hA hΩ hW ?_ ?_
    · rintro _ ⟨M, -, rfl⟩ I f hf
      exact hrV M I f hf
    · rintro _ ⟨M, -, rfl⟩ s
      exact hru M s
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    refine ⟨M, hM, Γ (r M), hΓΩ _, fun f f' hf ↦ ?_, hv _⟩
    obtain rfl : (r M).val f = f' := PiLp.ext fun i ↦ (hr M f i).trans (hf i).symm
    exact hΓ (r M) f
  · rintro ⟨M, hM, W, hWΩ, hWc, hWj⟩
    have hWΓ : W = Γ (r M) := by
      obtain ⟨z, hz⟩ := exists_eq_smul_of_implements hc (fun f ↦ hWc f _ (hr M f)) (hΓ (r M))
      have hzΩ : Ω = z • Ω := by simpa [hWΩ, hΓΩ] using congr($hz Ω)
      have hz1 : z = 1 := smul_left_injective ℂ (hc.norm_vacuum.symm ▸ one_ne_zero |>
        norm_ne_zero_iff.mp) (by simpa using hzΩ.symm)
      rw [hz, hz1, one_smul]
    refine ⟨r M, ⟨M, hM, rfl⟩, Subtype.ext (ContinuousLinearMap.ext fun x ↦ j.injective ?_)⟩
    rw [hv, hWj, hWΓ]
  · rintro _ ⟨_, ⟨M, -, rfl⟩, rfl⟩ g
    obtain ⟨W, hWc, hWj⟩ := hYW g
    exact exists_phase_of_comm hΓ hv hc (hrR M g) hWc hWj

end CftAnyons
