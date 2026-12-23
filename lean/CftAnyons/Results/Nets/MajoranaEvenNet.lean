/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.RealOrthonormalDenseSpan
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.MajoranaEvenNet.EvenRepresentation
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The even part of the real free fermion is a local Möbius-covariant net

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, the one-particle space of the real fermion on the
circle, and `j : H → F` an even part. The even algebras of the one-particle spaces of the arcs are a
local Möbius-covariant net on `H`. We do not claim that it is a Virasoro net.

## Main results

* `CftAnyons.exists_majoranaEvenNet`: the net, with a Hilbert basis of eigenvectors of the
  rotations.
* `CftAnyons.exists_not_commute_evenAlgebra_majoranaSpace`: the local algebras are not commutative.

## Implementation notes

The representation of `SL(2, ℝ)` on `ℓ²(ℕ)` maps `-1` to `-1`. So its second quantisation is a
representation on `H` that is trivial on the centre, and it descends to the Möbius group.
-/

@[expose] public section

open ContinuousLinearMap Submodule
open scoped ClosedSubmodule

namespace CftAnyons

section general

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- For vectors `v 0, v 1, v 2` that are orthonormal for the real part of the inner product the
commutator of the restrictions of `c (v 0) * c (v 1)` and `c (v 1) * c (v 2)` to the even part is
the restriction of `2 * c (v 0) * c (v 2)`, which is not zero.
`module: majorana-even-net.noncommutative` -/
theorem exists_not_commute_evenAlgebra (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {V : Set h} {v : Fin 3 → h} (hv : ∀ i, v i ∈ V)
    (hvv : ∀ i k, (inner ℂ (v i) (v k)).re = if i = k then 1 else 0) :
    ∃ a ∈ evenAlgebra c j V, ∃ b ∈ evenAlgebra c j V, ¬ Commute a b := by
  have hsq (i : Fin 3) (x : F) : c (v i) (c (v i) x) = x := by
    have hi : ‖v i‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact (hvv i i).trans (ite_eq_left rfl)
    have h := hc.mul_self (v i)
    rw [hi, Complex.ofReal_one, one_smul] at h
    exact DFunLike.congr_fun h x
  have hanti {i k : Fin 3} (hik : i ≠ k) (x : F) : c (v i) (c (v k) x) = -c (v k) (c (v i) x) := by
    have h := hc.anticomm (v i) (v k)
    rw [hvv, ite_eq_right hik, mul_zero, Complex.ofReal_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h x)
  have hgen (i k : Fin 3) (x : H) := apply_adjoint_generator (hj.apply_mem_range hc) (v i) (v k) x
  refine ⟨_, generator_mem_evenAlgebra c j (hv 0) (hv 1),
    _, generator_mem_evenAlgebra c j (hv 1) (hv 2), fun h ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hj.vacuum_mem_range
  -- Both products on the vacuum, as vectors of `F`.
  have h₁ := congrArg j (DFunLike.congr_fun h.eq ω)
  change j (adjoint j.toContinuousLinearMap (c (v 0) (c (v 1) (j (adjoint j.toContinuousLinearMap
    (c (v 1) (c (v 2) (j ω)))))))) = j (adjoint j.toContinuousLinearMap (c (v 1) (c (v 2) (j
      (adjoint j.toContinuousLinearMap (c (v 0) (c (v 1) (j ω)))))))) at h₁
  rw [hgen, hgen, hgen, hgen, hsq, hanti (i := 2) (k := 0) (by decide),
    hanti (i := 2) (k := 1) (by decide), map_neg, map_neg, map_neg, neg_neg,
    hanti (i := 1) (k := 0) (by decide), hsq, eq_neg_iff_add_eq_zero, ← two_smul ℂ,
    smul_eq_zero_iff_right two_ne_zero] at h₁
  have h₂ : Ω = 0 := by rw [← hω, ← hsq 2 (j ω), ← hsq 0 (c (v 2) (j ω)), h₁, map_zero, map_zero]
  exact one_ne_zero (hc.norm_vacuum.symm.trans (by rw [h₂, norm_zero]))

/-- If the unitaries `R θ` are diagonal in a Hilbert basis with the eigenvalues `exp (i θ E)`,
`0 ≤ E`, then the eigenvectors of all `R θ` with the eigenvalues `exp (i n θ)`, `n < 0`, are
zero. -/
private theorem eq_zero_of_forall_eq_exp_smul {ι : Type*} (b : HilbertBasis ι ℂ H) {E : ι → ℝ}
    (hE : ∀ i, 0 ≤ E i) {R : ℝ → unitary (H →L[ℂ] H)}
    (hR : ∀ θ i, (R θ : H →L[ℂ] H) (b i) = Complex.exp (θ * E i * Complex.I) • b i) {n : ℝ}
    (hn : n < 0) {ξ : H}
    (hξ : ∀ θ : ℝ, (R θ : H →L[ℂ] H) ξ = Complex.exp (n * θ * Complex.I) • ξ) : ξ = 0 := by
  refine b.eq_zero_of_inner_eq_zero fun i ↦ ?_
  have hEn : (E i : ℂ) - n ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith [hE i]
  have h := inner_map_map_of_mem_unitary (R (Real.pi / (E i - n))).2 (b i) ξ
  rw [hR, hξ, inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add,
    show (starRingEnd ℂ) (((Real.pi / (E i - n) : ℝ) : ℂ) * E i * Complex.I) +
      n * ((Real.pi / (E i - n) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        field_simp
        ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul] at h
  exact self_eq_neg.mp h.symm

/-- A strongly continuous unitary representation of `SL(2, ℝ)` that is trivial on `-1` descends to
the Möbius group. -/
private theorem exists_monoidHom_mobius (W : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (H →L[ℂ] H)) (hW : W (-1) = 1)
    (hWc : ∀ ξ, Continuous fun g ↦ (W g : H →L[ℂ] H) ξ) :
    ∃ U : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ →* unitary (H →L[ℂ] H),
      (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) = W g) ∧
      ∀ ξ, Continuous fun p ↦ (U p : H →L[ℂ] H) ξ := by
  refine ⟨QuotientGroup.lift _ W fun g hg ↦ ?_, fun g ↦ rfl, fun ξ ↦
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (hWc ξ)⟩
  obtain ⟨r, hr, hrg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
  obtain rfl | rfl := hr
  · rw [show g = 1 from Subtype.ext (hrg.symm.trans (map_one _))]
    exact map_one W
  · rw [show g = -1 from Subtype.ext (hrg.symm.trans ((map_neg _ _).trans
      (congrArg _ (map_one _))))]
    exact hW

end general

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- The complex span of the one-particle vectors localised in an arc is dense. -/
private theorem dense_span_majoranaSpace (I : ProperArc) :
    Dense (span ℂ (majoranaSpace (I : Set (OnePoint ℝ)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :
      Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  obtain ⟨K, hK⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  exact hK ▸ K.dense_span

/-- The even algebra of the real free fermion on a proper arc is not commutative.
`module: majorana-even-net.noncommutative` -/
theorem exists_not_commute_evenAlgebra_majoranaSpace (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (I : ProperArc) :
    ∃ a ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))),
      ∃ b ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))), ¬ Commute a b := by
  have hE : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun h ↦
    not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ))
      (ell2Basis ℕ).orthonormal.linearIndependent.finite
  obtain ⟨v, hv, hvv⟩ := exists_re_inner_eq_ite hE
    (V := (majoranaSpace (I : Set (OnePoint ℝ))).toSubmodule) (dense_span_majoranaSpace I) 3
  exact exists_not_commute_evenAlgebra hc hj hv hvv

/-- The one-particle spaces of disjoint arcs are orthogonal for the real part of the inner
product. -/
private theorem re_inner_majoranaSpace_eq_zero {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) J) {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ)))
    (hy : y ∈ majoranaSpace (J : Set (OnePoint ℝ))) : (inner ℂ x y).re = 0 := by
  have hJI : (J : Set (OnePoint ℝ)) ⊆ I.compl := by
    rw [ProperArc.coe_compl]
    exact interior_maximal h.subset_compl_left J.isOpen
  have hy' : y ∈ (majoranaSpace (I : Set (OnePoint ℝ)))ᗮ := by
    rw [majoranaSpace_arc_orthogonal]
    exact majoranaSpace_mono (by rw [Set.sdiff_eq_empty.mpr hJI]; exact Set.finite_empty) hy
  exact (ClosedSubmodule.mem_orthogonal _ _).mp hy' x hx

/-- The even part of the real free fermion on the circle is a local Möbius-covariant net. Its
algebra of an arc is the even algebra of the one-particle space of the arc. The even part has a
Hilbert basis, indexed by the finite sets `S` of natural numbers with an even number of elements, in
which the rotations are diagonal with the energies `∑ n ∈ S, (n + 1/2)`. The rotation by `θ` is the
restriction to the even part of every operator `W` on `F` that fixes the vacuum and intertwines the
field with the one-particle rotation `r`. There is exactly one such `W`, the second quantisation of
`r`; see `CftAnyons.IsFockRep.exists_unitary` for its existence.
`module: majorana-even-net.net` -/
theorem exists_majoranaEvenNet (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧ b ⟨∅, by simp⟩ = A.vacuum ∧
      (∀ (θ : ℝ) (S : {S : Finset ℕ // Even S.card}), (A.U (mobiusRot θ) : H →L[ℂ] H) (b S) =
        Complex.exp (θ * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S) ∧
      ∀ (θ : ℝ) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ n : ℕ, r (lp.single 2 n 1) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
          ∀ x, j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x) := by
  obtain ⟨u, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨W, b, hW, hWc, hbΩ, hWb, hWcov, hWdiag, hWj⟩ := hj.exists_representation hc
    (ell2Basis ℕ) u hcont hneg fun g ↦ Commute.neg_one_left g
  obtain ⟨U, hU, hUc⟩ := exists_monoidHom_mobius W hW hWc
  have hUb (θ : ℝ) (S : {S : Finset ℕ // Even S.card}) : (U (mobiusRot θ) : H →L[ℂ] H) (b S) =
      Complex.exp (θ * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S := by
    obtain ⟨g, hg, hgθ⟩ := mobiusRot_matrix θ
    rw [← hg, hU, hWdiag g _ (fun n ↦ by rw [ell2Basis_apply]; exact hrot θ g hgθ n),
      ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨{
    algebras := ⟨fun I ↦ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))), fun I J hIJ ↦
      evenAlgebra_mono hc j fun x hx ↦ subset_closure (subset_span (majoranaSpace_mono
        (by rw [Set.sdiff_eq_empty.mpr hIJ]; exact Set.finite_empty) hx))⟩
    locality := fun hIJ ↦ evenAlgebra_commute hc (hj.apply_mem_range hc) fun x hx y hy ↦
      re_inner_majoranaSpace_eq_zero hIJ hx hy
    U := U
    stronglyContinuous := hUc
    covariance := fun p I ↦ ?_
    positiveEnergy := fun n hn ξ hξ ↦ eq_zero_of_forall_eq_exp_smul b
      (E := fun S ↦ ∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) (fun S ↦ by positivity) hUb (n := n)
      (Int.cast_lt_zero.mpr hn) fun θ ↦ by simpa using hξ θ
    vacuum := b ⟨∅, by simp⟩
    vacuum_norm := b.orthonormal.1 _
    vacuum_invariant := fun p ↦ ?_
    vacuum_cyclic := ?_ }, b, fun I ↦ rfl, hbΩ, rfl, hUb, fun θ r T hr hT hTc x ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have himage : (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ''
        majoranaSpace (I : Set (OnePoint ℝ)) = majoranaSpace
          (((g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • I : ProperArc) :
            Set (OnePoint ℝ)) := by
      rw [coe_mobius_smul_arc]
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx ↦ (hsupp g _ x).mpr hx)
        fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := (Unitary.linearIsometryEquiv (u g)).surjective y
      exact ⟨x, (hsupp g _ x).mp hy, rfl⟩
    have hU' : U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)⁻¹ = W g⁻¹ := hU g⁻¹
    rw [hU', hU]
    exact (hWcov g _).trans (congrArg (fun V ↦ (evenAlgebra c j V : Set (H →L[ℂ] H))) himage)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact (hU g).symm ▸ hWb g
  · let I₀ : ProperArc := .positiveHalfLine
    refine (dense_evenAlgebra_vacuum hc hj (dense_span_majoranaSpace I₀) hbΩ).mono
      (Set.image_mono fun a ha ↦ Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨I₀, ha⟩))
  · obtain ⟨g, hg, hgθ⟩ := mobiusRot_matrix θ
    have hrg : r = u g := (ell2Basis ℕ).ext_clm fun n ↦ by
      rw [ell2Basis_apply, hr, hrot θ g hgθ n]
    exact (congrArg (fun V : unitary (H →L[ℂ] H) ↦ j ((V : H →L[ℂ] H) x)) (hg ▸ hU g)).trans
      (hWj g T hT (hrg ▸ hTc) x)

end CftAnyons
