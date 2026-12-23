/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.MajoranaMultipletSpace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertSchmidtSum
import CftAnyons.ForMathlib.PiLpCopies
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.MajoranaMultiplet.CommonArc
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SplitRotation

/-!
# The localised one-particle vectors of one and of several real fermions

Module `majorana-multiplet`. The localised one-particle vectors of the real fermion form a fermionic
standard localisation. The properties of such a localisation pass to finite Hilbert direct sums,
component by component, so the same holds for finitely many real fermions. The split rotation of one
fermion, applied in every component, is a split rotation for all of them: its Hilbert–Schmidt sum is
the one for a single fermion times the number of fermions.

## Main results

* `CftAnyons.isFermionicLocalisation_majoranaSpace`: one real fermion.
* `CftAnyons.IsFermionicLocalisation.piLp`: finite direct sums of a localisation.
* `CftAnyons.isFermionicLocalisation_majoranaMultipletSpace`: finitely many real fermions.
* `CftAnyons.exists_hilbertBasis_multiplet`: the standard basis of the one-particle space.
* `CftAnyons.exists_split_rotation_multiplet`: the split rotation.
-/

@[expose] public section

open ClosedSubmodule Set

namespace CftAnyons

/-- The localised one-particle vectors of the real fermion form a fermionic standard localisation.
`module: majorana-multiplet.one` -/
theorem isFermionicLocalisation_majoranaSpace : IsFermionicLocalisation majoranaSpace :=
  ⟨majoranaSpace_mono, majoranaSpace_orthogonal, majoranaSpace_union,
    exists_standardSubspace_majoranaSpace, exists_mem_majoranaSpace_compactlyInside⟩

/-- Inner continuity passes to finite direct sums: the arcs of the components lie in a common arc
compactly inside the given one. -/
private theorem IsFermionicLocalisation.exhaust_piLp {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    (hV : IsFermionicLocalisation V) {ι : Type*} [Fintype ι] (I : ProperArc)
    {x : PiLp 2 fun _ : ι ↦ h} (hx : x ∈ (V I).piLp ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ProperArc, J.CompactlyInside I ∧ ∃ y ∈ (V J).piLp ι, ‖x - y‖ < ε := by
  have hη : 0 < ε / (Fintype.card ι + 1) := by positivity
  choose J hJ y hy hxy using fun i ↦ hV.exhaust I (hx i) hη
  obtain ⟨K, hK, hJK⟩ := ProperArc.exists_compactlyInside_forall_le hJ
  refine ⟨K, hK, .toLp 2 y, fun i ↦ hV.mono ?_ (hy i), ?_⟩
  · rw [sdiff_eq_empty.mpr (ProperArc.coe_mono (hJK i))]
    exact finite_empty
  · refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    calc ‖x - .toLp 2 y‖ ^ 2 = ∑ i, ‖x i - y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
      _ ≤ ∑ _i : ι, (ε / (Fintype.card ι + 1)) ^ 2 := by gcongr with i; exact (hxy i).le
      _ = ε ^ 2 * (Fintype.card ι / (Fintype.card ι + 1) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, div_pow]
        ring
      _ < ε ^ 2 := by
        refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr ?_)
        nlinarith [(Fintype.card ι).cast_nonneg (α := ℝ)]

/-- A finite Hilbert direct sum of copies of a fermionic standard localisation is a fermionic
standard localisation. -/
theorem IsFermionicLocalisation.piLp {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    (ι : Type*) [Fintype ι] : IsFermionicLocalisation fun S ↦ (V S).piLp ι where
  mono hST := piLp_mono (hV.mono hST)
  orthogonal hS := by rw [orthogonal_piLp, hV.orthogonal hS]
  union hS := by rw [hV.union hS, piLp_sup]
  standard hS hS' := by
    obtain ⟨K, hK⟩ := hV.standard hS hS'
    refine ⟨⟨(V _).piLp ι, ?_, ?_⟩, rfl⟩
    · rw [mulI_piLp, ← piLp_inf, ← hK, K.IsSeparating, piLp_bot]
    · rw [mulI_piLp, ← piLp_sup, ← hK, K.IsCyclic, piLp_top]
  exhaust I _ hx _ hε := hV.exhaust_piLp I hx hε

/-- The localised one-particle vectors of finitely many real fermions form a fermionic standard
localisation. `module: majorana-multiplet.localisation` -/
theorem isFermionicLocalisation_majoranaMultipletSpace (ι : Type*) [Fintype ι] :
    IsFermionicLocalisation (majoranaMultipletSpace ι) :=
  isFermionicLocalisation_majoranaSpace.piLp ι

/-- The unit vectors at the modes `n` of the fermions `i` form a Hilbert basis of the one-particle
space of finitely many real fermions. `module: majorana-multiplet.basis` -/
theorem exists_hilbertBasis_multiplet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ e : HilbertBasis (ℕ × ι) ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ n i, e (n, i) = PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2) := by
  obtain ⟨e, he⟩ := (ell2Basis ℕ).exists_piLp (ι := ι)
  exact ⟨e, fun n i ↦ by rw [he, ell2Basis_apply]⟩

/-- For a real-linear isometry applied in every component, the antilinear part of a vector with one
nonzero component has the norm of the antilinear part of this component. -/
private theorem norm_antilinear_piLpWithLpProd_single {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (R : F ≃ₗᵢ[ℝ] WithLp 2 (F × F)) (i : ι) (u : F) :
    ‖R.piLpWithLpProd ι (PiLp.single 2 i u) +
        Complex.I • R.piLpWithLpProd ι (Complex.I • PiLp.single 2 i u)‖ =
      ‖R u + Complex.I • R (Complex.I • u)‖ := by
  let D (u : F) : WithLp 2 (F × F) := R u + Complex.I • R (Complex.I • u)
  let x : PiLp 2 fun _ : ι ↦ F := PiLp.single 2 i u
  have h : ‖WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ (D (x j)).fst,
      WithLp.toLp 2 fun j ↦ (D (x j)).snd)‖ ^ 2 = ‖D u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by simp [D, x, hj]) (by simp)]
    simp [WithLp.prod_norm_sq_eq_of_L2 (D u), x]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **The split rotation of finitely many real fermions.** If the arc `J` is compactly inside `I`,
there is a real-linear isometry of the one-particle space onto two copies of it that sends a vector
`x` to `(x, 0)` if it is localised in the complementary arc of `I` and to `(0, x)` if it is
localised in `J`, and whose antilinear part is Hilbert–Schmidt.
`module: majorana-multiplet.split` -/
theorem exists_split_rotation_multiplet (ι : Type) [Fintype ι] {I J : ProperArc}
    (hJ : J.CompactlyInside I) :
    ∃ R : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ]
        WithLp 2 ((PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ×
          PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ x ∈ majoranaMultipletSpace ι I.compl, R x = WithLp.toLp 2 (x, 0)) ∧
      (∀ x ∈ majoranaMultipletSpace ι J, R x = WithLp.toLp 2 (0, x)) ∧
      ∀ (κ : Type) (e : HilbertBasis κ ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2 := by
  classical
  obtain ⟨R, hR₁, hR₂, hR⟩ := exists_split_rotation hJ
  refine ⟨R.piLpWithLpProd ι, fun x hx ↦ ?_, fun x hx ↦ ?_, fun κ e ↦ ?_⟩
  · refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · exact congrArg WithLp.fst (hR₁ _ (hx i))
    · exact congrArg WithLp.snd (hR₁ _ (hx i))
  · refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · exact congrArg WithLp.fst (hR₂ _ (hx i))
    · exact congrArg WithLp.snd (hR₂ _ (hx i))
  · -- The sum does not depend on the basis, and for the standard one it is a finite sum of copies.
    obtain ⟨d, hd⟩ := (ell2Basis ℕ).exists_piLp (ι := ι)
    have h := tsum_enorm_antilinear_eq e d
      (R.piLpWithLpProd ι).toContinuousLinearEquiv.toContinuousLinearMap
    refine summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mpr (h.trans_ne ?_)
    refine summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mp ?_
    refine ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun n ↦ .of_finite, ?_⟩)
    refine ((hR ℕ (ell2Basis ℕ)).mul_left (Fintype.card ι : ℝ)).congr fun n ↦ ?_
    rw [tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h' := norm_antilinear_piLpWithLpProd_single R i (ell2Basis ℕ n)
    rw [← hd] at h'
    exact congrArg (· ^ 2) h'.symm

end CftAnyons
