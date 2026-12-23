/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.RealOrthonormalDenseSpan
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.LocalisedEvenNet.EvenRepresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The even algebras of a fermionic standard localisation are a local Möbius-covariant net

Let `V` be a fermionic standard localisation of a Hilbert space `h` on the circle, `(c, Ω)` a Fock
representation of `h` and `j : H → F` an even part. Let `SL(2, ℝ)` act on `h` by unitaries that move
the spaces `V S` as the Möbius maps move the sets `S`, with `-1` acting by `-1` and with
nonnegative energies of the rotations. Then the even algebras of the spaces of the arcs are a local
Möbius-covariant net on `H`.

## Main results

* `CftAnyons.IsFermionicLocalisation.exists_localMobiusNet`: the net, with a Hilbert basis of
  eigenvectors of the rotations.
* `CftAnyons.IsFermionicLocalisation.exists_not_commute`: the local algebras are not commutative if
  `h ≠ 0`.

## Implementation notes

The second quantisation of the representation of `SL(2, ℝ)` is a representation on `H` that is
trivial on the centre, so it descends to the Möbius group. The local algebras are not commutative
because `V I` contains three orthonormal vectors for the real part of the inner product. For this
`h` must have infinite dimension, and a fermionic standard localisation of a space of finite
dimension exists only for `h = 0`.

`module: localised-even-net`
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
the restriction of `2 * c (v 0) * c (v 2)`, which is not zero. -/
private theorem exists_not_commute_evenAlgebra (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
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

/-- Every nonempty open set of points of the circle contains a proper arc. -/
private theorem exists_properArc_subset {U : Set (OnePoint ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ProperArc, (J : Set (OnePoint ℝ)) ⊆ U := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_circleTurnPoint) c hq
  have hδ : 0 < min ε (1 / 4) := by positivity
  have hδ' := min_le_right ε (1 / 4)
  refine ⟨.ofTurnIoo (c - min ε (1 / 4)) (c + min ε (1 / 4)) (by linarith) (by linarith), ?_⟩
  rw [ProperArc.coe_ofTurnIoo, Set.image_subset_iff, ← Real.ball_eq_Ioo]
  exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεU

section localisation

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
  {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}

/-- The space of a set grows with the set. -/
private theorem IsFermionicLocalisation.mono_of_subset (hV : IsFermionicLocalisation V)
    {S T : Set (OnePoint ℝ)} (hST : S ⊆ T) : V S ≤ V T :=
  hV.mono (by rw [Set.sdiff_eq_empty.mpr hST]; exact Set.finite_empty)

/-- The spaces of disjoint arcs are orthogonal for the real part of the inner product. -/
private theorem IsFermionicLocalisation.re_inner_eq_zero (hV : IsFermionicLocalisation V)
    {I J : ProperArc} (hIJ : Disjoint (I : Set (OnePoint ℝ)) J) {x y : h} (hx : x ∈ V I)
    (hy : y ∈ V J) : (inner ℂ x y).re = 0 := by
  have hy' : y ∈ (V I)ᗮ := by
    rw [hV.orthogonal I.measurableSet_turns]
    exact hV.mono_of_subset hIJ.subset_compl_left hy
  exact (ClosedSubmodule.mem_orthogonal _ _).mp hy' x hx

/-- The complex span of the space of an arc is dense. -/
private theorem IsFermionicLocalisation.dense_span_arc (hV : IsFermionicLocalisation V)
    (I : ProperArc) : Dense (span ℂ (V I : Set h) : Set h) := by
  obtain ⟨K, hK⟩ := hV.standard (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  exact hK ▸ K.dense_span

/-- If the arc `J` is compactly inside the arc `I`, then `I` contains an arc disjoint from `J`. -/
private theorem exists_disjoint_properArc {I J : ProperArc} (hJ : J.CompactlyInside I) :
    ∃ K : ProperArc, (K : Set (OnePoint ℝ)) ⊆ I ∧ Disjoint (J : Set (OnePoint ℝ)) K := by
  have hne : ((I : Set (OnePoint ℝ)) \ closure J).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    have hcl : IsClosed (I : Set (OnePoint ℝ)) := by
      rw [subset_antisymm hem hJ]
      exact isClosed_closure
    have h₂ := I.property.2.2
    change (interior (I : Set (OnePoint ℝ))ᶜ).Nonempty at h₂
    rw [IsClopen.eq_univ ⟨hcl, I.isOpen⟩ I.isConnected.nonempty] at h₂
    simp at h₂
  obtain ⟨K, hK⟩ := exists_properArc_subset (I.isOpen.sdiff isClosed_closure) hne
  exact ⟨K, hK.trans Set.sdiff_subset,
    Set.disjoint_left.mpr fun x hxJ hxK ↦ (hK hxK).2 (subset_closure hxJ)⟩

/-- The only fermionic standard localisation of a space of finite dimension is that of `h = 0`. An
arc whose space has the least dimension contains two disjoint arcs with the same space, which is
then orthogonal to itself. -/
private theorem IsFermionicLocalisation.subsingleton_of_finiteDimensional
    (hV : IsFermionicLocalisation V) [FiniteDimensional ℂ h] : Subsingleton h := by
  have : FiniteDimensional ℝ h := Module.Finite.trans ℂ h
  let d (I : ProperArc) : ℕ := Module.finrank ℝ (V I).toSubmodule
  have : Nonempty ProperArc := ⟨.positiveHalfLine⟩
  let I := Function.argmin d
  have heq (L : ProperArc) (hL : (L : Set (OnePoint ℝ)) ⊆ I) : V L = V I :=
    ClosedSubmodule.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le (hV.mono_of_subset hL) (Function.argmin_le d L))
  obtain ⟨J, hJ, -⟩ := hV.exhaust I (x := 0) (zero_mem _) one_pos
  obtain ⟨K, hKI, hJK⟩ := exists_disjoint_properArc hJ
  have hbot (x : h) (hx : x ∈ V I) : x = 0 := by
    have h₀ := hV.re_inner_eq_zero hJK (heq J (subset_closure.trans hJ) ▸ hx) (heq K hKI ▸ hx)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((inner_self_eq_norm_sq (𝕜 := ℂ) x).symm.trans h₀))
  have hspan : span ℂ (V I : Set h) = ⊥ := span_eq_bot.mpr hbot
  have hd := hV.dense_span_arc I
  rw [hspan, bot_coe, dense_iff_closure_eq, closure_singleton] at hd
  exact Set.subsingleton_univ_iff.mp (hd ▸ Set.subsingleton_singleton)

end localisation

/-- **The even algebras of a fermionic standard localisation are a local Möbius-covariant net.** The
algebra of an arc is the even algebra of the space of the arc. The even part has a Hilbert basis,
indexed by the finite sets `S` with an even number of elements, in which the rotations are diagonal
with the energies `∑ k ∈ S, E k`. The Möbius map of `g` is represented by the restriction to the
even part of every operator `W` on `F` that fixes the vacuum and intertwines the field with `u g`.
There is exactly one such `W`, the second quantisation of `u g`; see
`CftAnyons.IsFockRep.exists_unitary` for its existence. `module: localised-even-net.net` -/
theorem IsFermionicLocalisation.exists_localMobiusNet {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    (hV : IsFermionicLocalisation V)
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
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (b : HilbertBasis {S : Finset κ // Even S.card} ℂ H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I)) ∧
      j A.vacuum = Ω ∧ b ⟨∅, by simp⟩ = A.vacuum ∧
      (∀ (θ : ℝ) (S : {S : Finset κ // Even S.card}), (A.U (mobiusRot θ) : H →L[ℂ] H) (b S) =
        Complex.exp (θ * (∑ k ∈ S.1, E k : ℝ) * Complex.I) • b S) ∧
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
        W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
          ∀ x, j ((A.U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
            W (j x) := by
  obtain ⟨W, b, hW, hWc, hbΩ, hWb, hWcov, hWdiag, hWj⟩ := hj.exists_even_secondQuantisation hc
    e u hcont hneg fun g ↦ Commute.neg_one_left g
  obtain ⟨U, hU, hUc⟩ := exists_monoidHom_mobius W hW hWc
  have hUb (θ : ℝ) (S : {S : Finset κ // Even S.card}) : (U (mobiusRot θ) : H →L[ℂ] H) (b S) =
      Complex.exp (θ * (∑ n ∈ S.1, E n : ℝ) * Complex.I) • b S := by
    obtain ⟨g, hg, hgθ⟩ := mobiusRot_matrix θ
    rw [← hg, hU, hWdiag g _ (fun n ↦ hrot θ g hgθ n),
      ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨{
    algebras := ⟨fun I ↦ evenAlgebra c j (V (I : Set (OnePoint ℝ))), fun I J hIJ ↦
      evenAlgebra_mono hc j fun x hx ↦ subset_closure (subset_span (hV.mono_of_subset hIJ hx))⟩
    locality := fun hIJ ↦ evenAlgebra_commute hc (hj.apply_mem_range hc) fun x hx y hy ↦
      hV.re_inner_eq_zero hIJ hx hy
    U := U
    stronglyContinuous := hUc
    covariance := fun p I ↦ ?_
    positiveEnergy := fun n hn ξ hξ ↦ eq_zero_of_forall_eq_exp_smul b
      (E := fun S ↦ ∑ n ∈ S.1, E n) (fun S ↦ Finset.sum_nonneg fun k _ ↦ hE k) hUb (n := n)
      (Int.cast_lt_zero.mpr hn) fun θ ↦ by simpa using hξ θ
    vacuum := b ⟨∅, by simp⟩
    vacuum_norm := b.orthonormal.1 _
    vacuum_invariant := fun p ↦ ?_
    vacuum_cyclic := ?_ }, b, fun I ↦ rfl, hbΩ, rfl, hUb, fun g T hT hTc x ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have himage : (u g : h →L[ℂ] h) ''
        V (I : Set (OnePoint ℝ)) = V
          (((g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • I : ProperArc) :
            Set (OnePoint ℝ)) := by
      rw [coe_mobius_smul_arc]
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx ↦ (hu g _ x).mpr hx)
        fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := (Unitary.linearIsometryEquiv (u g)).surjective y
      exact ⟨x, (hu g _ x).mp hy, rfl⟩
    have hU' : U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)⁻¹ = W g⁻¹ := hU g⁻¹
    rw [hU', hU]
    exact (hWcov g _).trans (congrArg (fun V ↦ (evenAlgebra c j V : Set (H →L[ℂ] H))) himage)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact (hU g).symm ▸ hWb g
  · let I₀ : ProperArc := .positiveHalfLine
    refine (dense_evenAlgebra_vacuum hc hj (hV.dense_span_arc I₀) hbΩ).mono
      (Set.image_mono fun a ha ↦ Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨I₀, ha⟩))
  · exact (congrArg (fun V : unitary (H →L[ℂ] H) ↦ j ((V : H →L[ℂ] H) x)) (hU g)).trans
      (hWj g T hT hTc x)

/-- **The even algebra of an arc is not commutative** if the one-particle space is not zero.
`module: localised-even-net.noncommutative` -/
theorem IsFermionicLocalisation.exists_not_commute {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    [Nontrivial h] (hV : IsFermionicLocalisation V)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) (I : ProperArc) :
    ∃ a ∈ evenAlgebra c j (V I), ∃ b ∈ evenAlgebra c j (V I), ¬ Commute a b := by
  have hh : ¬ FiniteDimensional ℂ h := fun _ ↦
    not_subsingleton h hV.subsingleton_of_finiteDimensional
  obtain ⟨v, hv, hvv⟩ := exists_re_inner_eq_ite hh (V := (V I).toSubmodule) (hV.dense_span_arc I) 3
  exact exists_not_commute_evenAlgebra hc hj hv hvv

end CftAnyons
