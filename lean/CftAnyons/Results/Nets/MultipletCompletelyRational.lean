/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Results.Nets.MultipletCompletelyRational.Energies
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.LocalisedEvenCovariance
import CftAnyons.Results.Nets.LocalisedEvenDuality
import CftAnyons.Results.Nets.LocalisedEvenIndex
import CftAnyons.Results.Nets.LocalisedEvenNet
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MultipletDiffeos

/-!
# The even part of n real free fermions is a completely rational vacuum net

The one-particle space of the real free fermions indexed by a finite set `ι` is the sum of `ι`
copies of the one-particle space of one real free fermion. The even part of the `n = |ι|` real free
fermions is a local Möbius-covariant net on the even part of a Fock representation of this space.
It satisfies every hypothesis that the common vacuum theorem makes on a chiral net, it has a unique
vacuum, and it is diffeomorphism covariant. No theorem of the literature is a hypothesis.

Even means even under the total parity of all fermions. So the net contains the products of two
different fermions, and these are what the dimension of the space of energy one counts.

## Main results

* `CftAnyons.exists_isCompletelyRationalVacuumNet_multiplet`: the net of a Fock representation.
* `CftAnyons.exists_multiplet_example`: for every `n ≥ 1` there is a completely rational chiral net
  with a unique vacuum that is diffeomorphism covariant, has arc algebras that do not commute, and
  has a space of energy one of dimension `n (n - 1) / 2`.
* `CategoryTheory.Center.exists_hasLatticeClauses_multiplet`: the common vacuum theorem for these
  nets.

The energies are in `CftAnyons.Results.Nets.MultipletCompletelyRational.Energies`. No identification
with a net constructed in another way is claimed. Of the two-interval index only finiteness is
stated. The sectors of the net are not discussed, and it is not claimed that the net without its
heat determines `n`.
-/

@[expose] public section

universe v u w

namespace CftAnyons

/-- The energy of a set of modes is zero if and only if the set is empty. -/
private theorem sum_half_integer_eq_zero_iff {ι : Type*} (S : {S : Finset (ℕ × ι) // Even S.card}) :
    ∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2) = 0 ↔ S = ⟨∅, by simp⟩ := by
  have hp (k : ℕ × ι) : (0 : ℝ) < k.1 + 1 / 2 := by positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hp k).le]
  refine ⟨fun h ↦ Subtype.ext (Finset.eq_empty_of_forall_notMem fun k hk ↦ (hp k).ne' (h k hk)), ?_⟩
  rintro rfl
  simp

section net

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the rotations of a net are diagonal in a Hilbert basis with the energies of the even sets of
modes, then the net has a heat with these energies, which generates the rotations. -/
private theorem exists_heat_of_modes {ι : Type*} [Finite ι] {A : LocalMobiusNet H}
    (b : HilbertBasis {S : Finset (ℕ × ι) // Even S.card} ℂ H) (hb : b ⟨∅, by simp⟩ = A.vacuum)
    (hU : ∀ (θ : ℝ) (S : {S : Finset (ℕ × ι) // Even S.card}),
      (A.U (mobiusRot θ) : H →L[ℂ] H) (b S) =
        Complex.exp (θ * (∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S) :
    ∃ X : H →L[ℂ] H,
      (∀ S : {S : Finset (ℕ × ι) // Even S.card},
        X (b S) = (Real.exp (-∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      NetDynamics A.vacuum (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t :=
  hb ▸ exists_heat_of_hilbertBasis b ⟨∅, by simp⟩ (fun S ↦ ∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2))
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) sum_half_integer_eq_zero_iff
    (fun _ ht ↦ (summable_exp_neg_sum_half_integer_multiplet ι ht).comp_injective
      Subtype.val_injective) (fun θ ↦ A.U (mobiusRot θ)) hU

/-- If the rotations of a net are diagonal in a Hilbert basis, and only the vacuum has the energy
zero, then the vacuum is unique. -/
private theorem hasUniqueVacuum_of_diagonal {κ : Type*} {A : LocalMobiusNet H}
    (b : HilbertBasis κ ℂ H) {o : κ} (ho : b o = A.vacuum) {E : κ → ℝ} (hE : ∀ i ≠ o, E i ≠ 0)
    (hU : ∀ (θ : ℝ) (i : κ),
      (A.U (mobiusRot θ) : H →L[ℂ] H) (b i) = Complex.exp (θ * E i * Complex.I) • b i) :
    A.HasUniqueVacuum := by
  intro ξ hξ
  refine ⟨inner ℂ (b o) ξ, (b.hasSum_repr ξ).unique ?_⟩
  rw [← ho, ← b.repr_apply_apply]
  refine hasSum_single o fun i hi ↦ ?_
  -- The rotation by `π / E i` changes the sign of `b i` and fixes `ξ`.
  have h := ContinuousLinearMap.inner_map_map_of_mem_unitary
    (A.U (mobiusRot (Real.pi / E i))).2 (b i) ξ
  rw [hξ, hU, inner_smul_left, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hE i hi),
    Complex.exp_pi_mul_I, map_neg, map_one, neg_one_mul] at h
  rw [b.repr_apply_apply, self_eq_neg.mp h.symm, zero_smul]

end net

section localisation

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

/-- The net of the even algebras of a fermionic localisation is a completely rational vacuum net if
it is diffeomorphism covariant, the localisation is Möbius covariant and has the isometries of the
split property, and the rotations have a heat. -/
private theorem IsFermionicLocalisation.isCompletelyRationalVacuumNet
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} {F H : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} [Nontrivial h]
    (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    (hu : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : h),
      (u g : h →L[ℂ] h) x ∈
        V ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔ x ∈ V S)
    {κ : Type*} (e : HilbertBasis κ ℂ h)
    (hR : ∀ I J : ProperArc, J.CompactlyInside I → ∃ R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h),
      (∀ x ∈ V I.compl, R x = WithLp.toLp 2 (x, 0)) ∧ (∀ x ∈ V J, R x = WithLp.toLp 2 (0, x)) ∧
      Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    (hD : A.IsDiffeomorphismCovariant) {X : H →L[ℂ] H}
    (hX : NetDynamics A.vacuum (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) :
    IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X where
  dynamics := hX
  rotation := A.toCircleNet_isRotationCovariant
  haag := hV.isHaagDual hc hj hA
  additive := hV.isStronglyAdditive u hu hc hj hA
  implementers := hD.imp fun _ h ↦ ⟨h.1, h.2.1⟩
  split := hV.hasSplitProperty e hR hc hj hA
  index _ _ h₁ h₂ h₁₂ :=
    let ⟨E, hE, hle⟩ :=
      hV.exists_isNormalExpectation_twoArcDual (A := A.toCircleNet) u hu e hR hc hj hA h₁ h₂ h₁₂
    ⟨E, hE, 4⁻¹, by norm_num, hle⟩

/-- An operator with the phases of the rotation through `θ` on a Hilbert basis is the unitary of the
rotation matrix. So its implementers restrict to the rotation of the net. -/
private theorem rotation_apply_of_implements {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {A : LocalMobiusNet H}
    {u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h)}
    (hW : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
      W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
        ∀ x, j ((A.U (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) : H →L[ℂ] H) x) =
          W (j x))
    {κ : Type*} (e : HilbertBasis κ ℂ h) {a : κ → ℂ} {θ : ℝ}
    (hu : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ k, (u g : h →L[ℂ] h) (e k) = a k • e k)
    {r : h →L[ℂ] h} (hr : ∀ k, r (e k) = a k • e k) {W : F →L[ℂ] F} (hWΩ : W Ω = Ω)
    (hWc : ∀ f, W * c f = c (r f) * W) (x : H) :
    j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x) := by
  obtain ⟨g, hg, hgθ⟩ := mobiusRot_matrix θ
  obtain rfl : r = u g := e.ext_clm fun k ↦ by rw [hr, hu g hgθ]
  exact hg ▸ hW g W hWΩ hWc x

end localisation

/-- The one-particle space of at least one real fermion is not zero. -/
private theorem nontrivial_multiplet (ι : Type*) [Finite ι] [Nonempty ι] :
    Nontrivial (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨e, -⟩ := exists_hilbertBasis_multiplet ι
  exact ⟨_, _, e.orthonormal.ne_zero (0, Classical.arbitrary ι)⟩

/-- **The even part of n real free fermions is a completely rational vacuum net.** Let `ι` be a
finite nonempty set with `n` elements. For a Fock representation of the one-particle space of the
real fermions indexed by `ι`, with an even part `j`, there are a local Möbius-covariant net, whose
algebra of an arc is the even algebra of the one-particle vectors localised in the arc, a heat `X`,
and a Hilbert basis indexed by the sets of an even number of modes `(k, i)`, such that the rotations
and `X` are diagonal with the sum of the energies `k + 1 / 2` of the modes. The net with its
rotations and `X` is a completely rational vacuum net, and `X` generates the rotations. The net has
a unique vacuum and is diffeomorphism covariant. The rotation through `θ` is the restriction of
every operator of the Fock space that fixes the vacuum and implements the phases
`exp (i (k + 1 / 2) θ)` of the modes. `module: multiplet-completely-rational.net` -/
theorem exists_isCompletelyRationalVacuumNet_multiplet (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F H : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H)
      (b : HilbertBasis {S : Finset (ℕ × ι) // Even S.card} ℂ H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      j A.vacuum = Ω ∧ b ⟨∅, by simp⟩ = A.vacuum ∧
      (∀ (θ : ℝ) (S : {S : Finset (ℕ × ι) // Even S.card}),
        (A.U (mobiusRot θ) : H →L[ℂ] H) (b S) =
          Complex.exp (θ * (∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S) ∧
      (∀ S : {S : Finset (ℕ × ι) // Even S.card},
        X (b S) = (Real.exp (-∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      (∀ (θ : ℝ) (r : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ (n : ℕ) (i : ι), r (PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) •
            PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
        ∀ x, j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x)) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant := by
  obtain ⟨u, R, hneg, hcont, hu, hrot, hRV, hRmul, hRloc, hRsum, hRfam, hRu, -⟩ :=
    exists_multiplet_symmetries ι
  obtain ⟨e, he⟩ := exists_hilbertBasis_multiplet ι
  have hV := isFermionicLocalisation_majoranaMultipletSpace ι
  have := nontrivial_multiplet ι
  obtain ⟨A, b, hA, hΩ, hb, hU, hW⟩ := hV.exists_localMobiusNet u hneg hcont hu e
    (E := fun k ↦ (k.1 : ℝ) + 1 / 2) (fun _ ↦ by positivity)
    (fun θ g hg k ↦ by simpa [he] using hrot θ g hg k.1 k.2) hc hj
  have hD : A.IsDiffeomorphismCovariant := hV.isDiffeomorphismCovariant u e R hRV hRmul hRloc
    (fun g ↦ hRsum g _ e) (fun n S Φ d h₁ h₂ ↦ (hRfam n S Φ d h₁ h₂).imp id fun h ↦ h _ e)
    hRu hc hj hA hW
  obtain ⟨X, hXb, hX, ht⟩ := exists_heat_of_modes b hb hU
  refine ⟨A, X, b, hA, hΩ, hb, hU, hXb, fun θ r W hr hWΩ hWc ↦ ?_,
    hV.isCompletelyRationalVacuumNet u hu e (fun I J hJ ↦ ?_) hc hj hA hD hX, ht,
    hasUniqueVacuum_of_diagonal b hb (fun S ↦ mt (sum_half_integer_eq_zero_iff S).mp) hU, hD⟩
  · exact rotation_apply_of_implements hW e (fun g hg k ↦ he k.1 k.2 ▸ hrot θ g hg k.1 k.2)
      (fun k ↦ he k.1 k.2 ▸ hr k.1 k.2) hWΩ hWc
  · obtain ⟨R, h₁, h₂, h₃⟩ := exists_split_rotation_multiplet ι hJ
    exact ⟨R, h₁, h₂, h₃ _ e⟩

/-- **The nets of n real free fermions.** For every `n ≥ 1` there is a completely rational chiral
net, the even part of n real free fermions, with a unique vacuum. It is diffeomorphism covariant,
its arc algebras do not commute, and its space of energy one has the dimension `n (n - 1) / 2`. This
space has finite dimension by `finrank_eigenspace_energy_one`.
`module: multiplet-completely-rational.example` -/
theorem exists_multiplet_example (n : ℕ) (hn : 1 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
        A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧
        (∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b) ∧
        Module.finrank ℂ (Module.End.eigenspace (X : H →ₗ[ℂ] H) (Real.exp (-1) : ℂ)) =
          n.choose 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep (PiLp 2 fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2)
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  obtain ⟨A, X, b, hA, -, -, -, hb, -, hX, ht, hvac, hdiff⟩ :=
    exists_isCompletelyRationalVacuumNet_multiplet (Fin n) hc hj
  have := nontrivial_multiplet (Fin n)
  refine ⟨H, _, _, _, A, X, hX, ht, hvac, hdiff, fun I ↦ hA I ▸
    (isFermionicLocalisation_majoranaMultipletSpace (Fin n)).exists_not_commute hc hj I, ?_⟩
  simpa using (finrank_eigenspace_energy_one (Fin n) b hb).2

end CftAnyons

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for the even part of n real free fermions.** One net and one heat
have the lattice clauses on every unit site of every unitary fusion category. It is the chiral case
of `uniformInverse_completelyRational` for the net of
`CftAnyons.exists_isCompletelyRationalVacuumNet_multiplet`, with the properties stated there.

The category has no relation to the net: the theorem realises every completely rational net on every
unit site, and the coefficients of the lattice Hamiltonians are computed from the supplied energy
`-log X`. Nothing is said on the sectors of the net.

The limits of `uniformInverse_completelyRational` stay: one term of the Hamiltonian contains the
whole matrix of the truncated energy, the couplings grow, and only copies of the unit are used.
`module: multiplet-completely-rational.realised` -/
theorem exists_hasLatticeClauses_multiplet (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F H : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      j A.vacuum = Ω ∧
      (∀ (θ : ℝ) (r : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ (n : ℕ) (i : ι), r (PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) •
            PiLp.single 2 i (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2)) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
        ∀ x, j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x)) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧
      ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C),
        ∃ (D' : (Center.isUnitary C).FullSubcategory)
          (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
          IsCentralPairing u.unitaryObj D' ∧
            HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
              (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨A, X, -, hA, hΩ, -, -, -, hW, hX, ht, hvac, hdiff⟩ :=
    exists_isCompletelyRationalVacuumNet_multiplet ι hc hj
  refine ⟨A, X, hA, hΩ, hW, hX, ht, hvac, hdiff, fun u ↦ ?_⟩
  obtain ⟨D', P, hP, hD, h, -⟩ := uniformInverse_completelyRational u
  exact ⟨D', P, hP, hD, h A X hX ht⟩

end CategoryTheory.Center
