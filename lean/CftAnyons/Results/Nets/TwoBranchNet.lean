/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.TwoBranchSpace
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.RealOrthonormalDenseSpan
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.EvenDuality
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.TwoBranchSpace

/-!
# The even part of two branches of the real free fermion is a Haag dual net

Let `(c, Ω)` be a Fock representation of the one-particle space of two branches of the real fermion,
one moving to the right and one to the left, and `j : H → F` an even part. The even algebras of the
one-particle spaces of the arcs are a net on the circle on `H`. It is Haag dual and inner
continuous, and its vacuum is cyclic and separating for the algebra of every arc.

This is the even part of the vacuum sector of two branches. It is not the Ising conformal field
theory: there is no spin field and no Ramond sector. No covariance is stated.

## Implementation notes

The two fields of a generator are approximated in two different arcs compactly inside `I`. So inner
continuity needs an arc compactly inside `I` that contains both of them.
-/

@[expose] public section

open Set
open scoped ClosedSubmodule

namespace CftAnyons

/-- Two arcs compactly inside a third one lie in one arc compactly inside it. -/
private theorem exists_compactlyInside_of_pair {I J₁ J₂ : ProperArc} (h₁ : J₁.CompactlyInside I)
    (h₂ : J₂.CompactlyInside I) :
    ∃ J : ProperArc, J.CompactlyInside I ∧ (J₁ : Set (OnePoint ℝ)) ⊆ J ∧
      (J₂ : Set (OnePoint ℝ)) ⊆ J := by
  obtain ⟨p, hp⟩ := I.property.2.2
  rw [interior_compl] at hp
  obtain ⟨s, rfl⟩ := circleTurnPoint_surjective p
  obtain ⟨a, b, hsa, hab, hbs, hI⟩ := I.turnArc_of_cut hp
  -- In the chart from the common cut the closed turns of an arc compactly inside `I` lie in `I`.
  have key {J : ProperArc} (h : J.CompactlyInside I) : ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧
      (J : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a' b' := by
    obtain ⟨a', b', hsa', hab', hbs', hJ⟩ :=
      J.turnArc_of_cut (c := s) fun hs ↦ hp (subset_closure (h hs))
    have hmem : ∀ x ∈ Icc a' b', x ∈ Ioo a b := fun x hx ↦ by
      have hxI := h (by rw [hJ, closure_turnPoint_image_Ioo hab']; exact mem_image_of_mem _ hx)
      obtain ⟨y, hy, he⟩ := hI.subset hxI
      rwa [← circleTurnPoint_injOn_Ico s ⟨(hsa.trans hy.1).le, hy.2.trans hbs⟩
        ⟨hsa'.le.trans hx.1, hx.2.trans_lt hbs'⟩ he]
    exact ⟨a', b', (hmem a' (left_mem_Icc.2 hab'.le)).1, hab',
      (hmem b' (right_mem_Icc.2 hab'.le)).2, hJ⟩
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hJ₁⟩ := key h₁
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hJ₂⟩ := key h₂
  have ha : a < min a₁ a₂ := lt_min ha₁ ha₂
  have hb : max b₁ b₂ < b := max_lt hb₁ hb₂
  have hlt : min a₁ a₂ < max b₁ b₂ := (min_le_left _ _).trans_lt (hab₁.trans_le (le_max_left _ _))
  refine ⟨.ofTurnIoo (min a₁ a₂) (max b₁ b₂) hlt (by linarith), ?_, ?_, ?_⟩
  · rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo, hI]
    exact image_mono (Icc_subset_Ioo ha hb)
  · rw [hJ₁, ProperArc.coe_ofTurnIoo]
    exact image_mono (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _))
  · rw [hJ₂, ProperArc.coe_ofTurnIoo]
    exact image_mono (Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _))

/-- The spaces of the arcs compactly inside a proper arc span a dense part of the space of the
arc. -/
private theorem twoBranchSpace_subset_closure_span (I : ProperArc) :
    (twoBranchSpace (I : Set (OnePoint ℝ)) : Set TwoBranchL2) ⊆
      closure (Submodule.span ℝ (⋃ (J : ProperArc) (_ : J.CompactlyInside I),
        (twoBranchSpace (J : Set (OnePoint ℝ)) : Set TwoBranchL2)) : Set TwoBranchL2) := by
  refine fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨J₁, hJ₁, u, hu, hpu⟩ := exists_mem_majoranaSpace_compactlyInside I hp.1 (half_pos hε)
  obtain ⟨J₂, hJ₂, v, hv, hpv⟩ := exists_mem_majoranaSpace_compactlyInside I hp.2 (half_pos hε)
  refine ⟨WithLp.toLp 2 (star u, 0) + WithLp.toLp 2 (0, v), add_mem
    (Submodule.subset_span (mem_iUnion₂_of_mem hJ₁ ⟨by simpa using hu, zero_mem _⟩))
    (Submodule.subset_span (mem_iUnion₂_of_mem hJ₂ ⟨by simp, hv⟩)), ?_⟩
  have hsub : p - (WithLp.toLp 2 (star u, 0) + WithLp.toLp 2 (0, v)) =
      WithLp.toLp 2 (star (star p.fst - u), 0) + WithLp.toLp 2 (0, p.snd - v) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  rw [dist_eq_norm, hsub]
  refine (norm_add_le _ _).trans_lt ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, norm_star]
  linarith

/-- The complex span of the one-particle vectors of two branches localised in an arc is dense. -/
private theorem dense_span_twoBranchSpace (I : ProperArc) :
    Dense (Submodule.span ℂ (twoBranchSpace (I : Set (OnePoint ℝ)) : Set TwoBranchL2) :
      Set TwoBranchL2) := by
  obtain ⟨K, hK⟩ := exists_standardSubspace_twoBranchSpace I
  exact hK ▸ K.dense_span

/-- The one-particle spaces of disjoint arcs are orthogonal for the real part of the inner
product. -/
private theorem re_inner_twoBranchSpace_eq_zero {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) J) {p q : TwoBranchL2}
    (hp : p ∈ twoBranchSpace (I : Set (OnePoint ℝ)))
    (hq : q ∈ twoBranchSpace (J : Set (OnePoint ℝ))) : (inner ℂ p q).re = 0 := by
  have hJI : (J : Set (OnePoint ℝ)) ⊆ I.compl := by
    rw [ProperArc.coe_compl]
    exact interior_maximal h.subset_compl_left J.isOpen
  have hq' := twoBranchSpace_mono hJI hq
  rw [← twoBranchSpace_arc_orthogonal] at hq'
  exact ClosedSubmodule.mem_orthogonal_iff_re.mp hq' p hp

/-- The one-particle space of two branches has infinite dimension. -/
private theorem not_finiteDimensional_twoBranchL2 : ¬ FiniteDimensional ℂ TwoBranchL2 := fun h ↦ by
  have hfin : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    .of_surjective (WithLp.sndₗ 2 ℂ _ _ : TwoBranchL2 →ₗ[ℂ] _) fun y ↦ ⟨WithLp.toLp 2 (0, y), rfl⟩
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ))
    (ell2Basis ℕ).orthonormal.linearIndependent.finite

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- An operator that commutes with the even algebras of all arcs compactly inside `I` commutes with
the even algebra of `I`. -/
private theorem mem_commutant_of_compactlyInside (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {I : ProperArc} {T : H →L[ℂ] H} (hT : ∀ J : ProperArc, J.CompactlyInside I →
      T ∈ (evenAlgebra c j (twoBranchSpace (J : Set (OnePoint ℝ)))).commutant) :
    T ∈ (evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ)))).commutant := by
  have hj' := hj.apply_mem_range hc
  have hW : T ∈ (evenAlgebra c j (⋃ (J : ProperArc) (_ : J.CompactlyInside I),
      (twoBranchSpace (J : Set (OnePoint ℝ)) : Set TwoBranchL2))).commutant := by
    refine (mem_evenAlgebra_commutant_iff hc hj' _ T).mpr fun f hf g hg ↦ ?_
    obtain ⟨J₁, hJ₁, hf⟩ := mem_iUnion₂.mp hf
    obtain ⟨J₂, hJ₂, hg⟩ := mem_iUnion₂.mp hg
    obtain ⟨J, hJ, h₁, h₂⟩ := exists_compactlyInside_of_pair hJ₁ hJ₂
    exact (mem_evenAlgebra_commutant_iff hc hj' _ T).mp (hT J hJ) f (twoBranchSpace_mono h₁ hf)
      g (twoBranchSpace_mono h₂ hg)
  rw [VonNeumannAlgebra.mem_commutant_iff] at hW ⊢
  exact fun a ha ↦ hW a (evenAlgebra_mono hc j (twoBranchSpace_subset_closure_span I) ha)

/-- The even algebra of two branches on a proper arc is not commutative. -/
private theorem exists_not_commute_evenAlgebra_twoBranchSpace (hc : IsFockRep c Ω)
    (hj : IsEvenPart c Ω j) (I : ProperArc) :
    ∃ a ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))),
      ∃ b ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))), ¬ Commute a b := by
  obtain ⟨v, hv, hvv⟩ := Submodule.exists_re_inner_eq_ite not_finiteDimensional_twoBranchL2
    (V := (twoBranchSpace (I : Set (OnePoint ℝ))).toSubmodule) (dense_span_twoBranchSpace I) 3
  exact exists_not_commute_evenAlgebra hc hj hv hvv

/-- **The even part of two branches of the real free fermion is a net on the circle.** Its algebra
of an arc is the even algebra of the one-particle vectors of two branches that are localised in the
arc. The net is Haag dual and inner continuous, its vacuum is cyclic and separating for the algebra
of every arc, and no algebra of an arc is commutative. `module: two-branch-net.net` -/
theorem exists_twoBranchNet (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ B : CircleNet H, (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) ∧ j B.vacuum = Ω ∧
      B.IsHaagDual ∧ B.HasCyclicSeparatingVacuum ∧ B.IsInnerContinuous ∧
      ∀ I, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b := by
  obtain ⟨ω, hω⟩ := hj.vacuum_mem_range
  have hmono {I J : ProperArc} (hIJ : I ≤ J) : evenAlgebra c j (twoBranchSpace I) ≤
      evenAlgebra c j (twoBranchSpace J) :=
    evenAlgebra_mono hc j fun _ hp ↦ subset_closure (Submodule.subset_span
      (twoBranchSpace_mono hIJ hp))
  have hloc {I J : ProperArc} (hIJ : Disjoint (I : Set (OnePoint ℝ)) J) :
      ∀ a ∈ evenAlgebra c j (twoBranchSpace I), ∀ b ∈ evenAlgebra c j (twoBranchSpace J),
        Commute a b :=
    evenAlgebra_commute hc (hj.apply_mem_range hc) fun _ hp _ hq ↦
      re_inner_twoBranchSpace_eq_zero hIJ hp hq
  have hcyc (I : ProperArc) :=
    dense_evenAlgebra_vacuum hc hj (dense_span_twoBranchSpace I) hω
  refine ⟨{
    algebras := ⟨fun I ↦ evenAlgebra c j (twoBranchSpace I), fun I J ↦ hmono⟩
    locality := hloc
    vacuum := ω
    vacuum_norm := by rw [← j.norm_map, hω, hc.norm_vacuum] }, fun _ ↦ rfl, hω, fun I ↦ ?_,
    fun I ↦ ⟨hcyc I, fun a ha haω ↦ ?_⟩, fun I ↦ subset_antisymm (fun a ha T hT ↦ ?_) ?_,
    exists_not_commute_evenAlgebra_twoBranchSpace hc hj⟩
  · obtain ⟨K, hK⟩ := exists_standardSubspace_twoBranchSpace I
    have h := evenAlgebra_commutant hc hj K
    rw [hK, twoBranchSpace_arc_orthogonal] at h
    exact h.symm
  · have hI : Disjoint (I : Set (OnePoint ℝ)) I.compl := by
      rw [ProperArc.coe_compl]
      exact disjoint_compl_right.mono_right interior_subset
    refine DFunLike.coe_injective (Continuous.ext_on (hcyc I.compl) a.continuous
      (0 : H →L[ℂ] H).continuous ?_)
    rintro _ ⟨b, hb, rfl⟩
    have h := DFunLike.congr_fun (hloc hI a ha b hb).eq ω
    exact h.trans ((congrArg b haω).trans (map_zero b))
  · refine (VonNeumannAlgebra.mem_commutant_iff.mp (mem_commutant_of_compactlyInside hc hj
      fun J hJ ↦ VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ ?_) a ha).symm
    exact hT b (mem_iUnion₂_of_mem hJ hb)
  · rw [← VonNeumannAlgebra.centralizer_centralizer]
    exact centralizer_subset (centralizer_subset (iUnion₂_subset fun J hJ ↦
      hmono (subset_closure.trans hJ)))

end CftAnyons
