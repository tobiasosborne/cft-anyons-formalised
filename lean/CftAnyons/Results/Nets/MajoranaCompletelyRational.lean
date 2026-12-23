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
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StripUnitary
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaSplit
import CftAnyons.Results.Fermion.MajoranaTwoInterval
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.MajoranaDiffeoCovariance
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaImplementers

/-!
# The even part of the real free fermion is a completely rational vacuum net

The real free fermion is one chiral component of the massless Majorana field, in its Neveu–Schwarz
vacuum representation. Its even part is a local Möbius-covariant net whose arc algebras do not
commute. It satisfies every hypothesis that the common vacuum theorem makes on a chiral net: a heat
with finite trace that generates the rotations, Haag duality, strong additivity, projectively
continuous local implementers of the diffeomorphisms of the circle, the split property and finite
two-interval index. No theorem of the literature is a hypothesis.

It has a unique vacuum and is diffeomorphism covariant in the sense of Weiner,
arXiv:math-ph/0507066v1, Definition 2.1 (our condition of continuity is equivalent to the one there,
see `diffeomorphism-covariant-net`). So it is a conformal net: the even part of the real free
fermion.

* `CftAnyons.exists_isCompletelyRationalVacuumNet_majorana`: the net of a Fock representation.
* `CftAnyons.exists_chiral_example`: there is a completely rational chiral net with a unique vacuum
  that is diffeomorphism covariant and has arc algebras that do not commute.
* `CategoryTheory.Center.exists_hasLatticeClauses_majorana`: the common vacuum theorem for this net.

No identification with a net constructed in another way is claimed, and no central charge is
computed. Of the two-interval index only finiteness is stated, its value is not computed. The
sectors of the net are not discussed.
-/

@[expose] public section

universe v u w

namespace CftAnyons

/-- If the rotations of a net are diagonal in a Hilbert basis, and only the vacuum has the energy
zero, then the vacuum is unique. -/
private theorem hasUniqueVacuum_of_hilbertBasis {κ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : LocalMobiusNet H} (b : HilbertBasis κ ℂ H)
    {o : κ} (ho : b o = A.vacuum) {E : κ → ℝ} (hE : ∀ i ≠ o, E i ≠ 0)
    (hU : ∀ (θ : ℝ) (i : κ),
      (A.U (mobiusRot θ) : H →L[ℂ] H) (b i) = Complex.exp (θ * E i * Complex.I) • b i) :
    A.HasUniqueVacuum := by
  intro ξ hξ
  have h₀ (i : κ) (hi : i ≠ o) : inner ℂ (b i) ξ = 0 := by
    -- the rotation by `π / E i` changes the sign of `b i` and fixes `ξ`
    have h : (A.U (mobiusRot (Real.pi / E i)) : H →L[ℂ] H) (b i) = -b i := by
      rw [hU, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hE i hi), Complex.exp_pi_mul_I, neg_one_smul]
    have h' := (Unitary.linearIsometryEquiv (A.U (mobiusRot (Real.pi / E i)))).inner_map_map (b i) ξ
    change inner ℂ ((A.U _ : H →L[ℂ] H) (b i)) ((A.U _ : H →L[ℂ] H) ξ) = _ at h'
    rw [h, hξ, inner_neg_left] at h'
    exact self_eq_neg.mp h'.symm
  refine ⟨inner ℂ (b o) ξ, (b.hasSum_repr ξ).unique ?_⟩
  rw [← ho, ← b.repr_apply_apply]
  refine hasSum_single o fun i hi ↦ ?_
  rw [b.repr_apply_apply, h₀ i hi, zero_smul]

/-- **The even part of the real free fermion is a completely rational vacuum net.** For a Fock
representation of `ℓ²(ℕ)` with an even part `j` there are a local Möbius-covariant net, whose
algebra of an arc is the even algebra of the one-particle vectors localised in the arc, and a heat
`X` such that the net with its rotations and `X` is a completely rational vacuum net and `X`
generates the rotations. The net has a unique vacuum and is diffeomorphism covariant. The rotation
through `θ` is the restriction of every operator of the Fock space that fixes the vacuum and
implements the phases `exp (i (n + 1 / 2) θ)` of the one-particle modes. There is exactly one such
operator, see `CftAnyons.IsFockRep.exists_unitary` for its existence.
`module: majorana-completely-rational.net` -/
theorem exists_isCompletelyRationalVacuumNet_majorana {F H : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧
      (∀ (θ : ℝ) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ n : ℕ, r (lp.single 2 n 1) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
        ∀ x, j ((A.U (mobiusRot θ) : H →L[ℂ] H) x) = W (j x)) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant := by
  obtain ⟨A, b, hA, hΩ, hb, hU, hW, hmob⟩ := exists_majoranaEvenNet hc hj
  have hp (n : ℕ) : (0 : ℝ) < n + 1 / 2 := by positivity
  have hE (S : {S : Finset ℕ // Even S.card}) :
      ∑ n ∈ S.1, ((n : ℝ) + 1 / 2) = 0 ↔ S = ⟨∅, by simp⟩ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ (hp n).le]
    refine ⟨fun h ↦ Subtype.ext (Finset.eq_empty_of_forall_notMem fun n hn ↦ (hp n).ne' (h n hn)),
      ?_⟩
    rintro rfl
    simp
  obtain ⟨X, -, hX, ht⟩ := exists_heat_of_hilbertBasis b ⟨∅, by simp⟩
    (fun S ↦ ∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) (fun S ↦ Finset.sum_nonneg fun n _ ↦ (hp n).le)
    hE
    (fun t ht ↦ (summable_exp_neg_sum_half_integer ht).comp_injective Subtype.val_injective)
    (fun θ ↦ A.U (mobiusRot θ)) hU
  exact ⟨A, X, hA, hΩ, hW, {
    dynamics := show NetDynamics A.vacuum _ X from hb ▸ hX
    rotation := A.toCircleNet_isRotationCovariant
    haag := isHaagDual_of_algebras_eq hc hj hA
    additive := isStronglyAdditive_of_algebras_eq hc hj hA
    implementers :=
      let ⟨U, hU, hcont, _⟩ := exists_implementers_of_algebras_eq hc hj hA
      ⟨U, hU, hcont⟩
    split := hasSplitProperty_of_evenAlgebra_majoranaSpace hc hj hA
    index := hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace hc hj hA }, ht,
    hasUniqueVacuum_of_hilbertBasis b hb (fun S hS ↦ (hE S).not.mpr hS) hU,
    isDiffeomorphismCovariant_of_algebras_eq hc hj hA hmob⟩

/-- **A completely rational chiral net exists.** There is a local Möbius-covariant net that
satisfies every hypothesis of the chiral case of
`CategoryTheory.Center.uniformInverse_completelyRational`, has a unique vacuum and is diffeomorphism
covariant, and the algebra of every proper arc is not commutative. The proof takes the even part of
the real free fermion.
`module: majorana-completely-rational.example` -/
theorem exists_chiral_example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
        A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧
        ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b := by
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep (lp (fun _ : ℕ ↦ ℂ) 2)
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  obtain ⟨A, X, hA, -, -, hX, ht, hvac, hdiff⟩ :=
    exists_isCompletelyRationalVacuumNet_majorana hc hj
  exact ⟨H, _, _, _, A, X, hX, ht, hvac, hdiff, fun I ↦
    hA I ▸ exists_not_commute_evenAlgebra_majoranaSpace hc hj I⟩

end CftAnyons

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for the even part of the real free fermion.** One net and one heat
have the lattice clauses on every unit site of every unitary fusion category. It is the chiral case
of `uniformInverse_completelyRational` for the net of
`CftAnyons.exists_isCompletelyRationalVacuumNet_majorana`, with the properties stated there.

The category has no relation to the net: the theorem realises every completely rational net on every
unit site, and the coefficients of the lattice Hamiltonians are computed from the supplied energy
`-log X`. Nothing is said on the sectors of the net.

The limits of `uniformInverse_completelyRational` stay: one term of the Hamiltonian contains the
whole matrix of the truncated energy, the couplings grow, and only copies of the unit are used.
These are not the Hamiltonians of the critical Ising chain or of a free fermion chain.
`module: majorana-completely-rational.realised` -/
theorem exists_hasLatticeClauses_majorana {F H : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧
      (∀ (θ : ℝ) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ n : ℕ, r (lp.single 2 n 1) =
          Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1) →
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
  obtain ⟨A, X, hA, hΩ, hW, hX, ht, hvac, hdiff⟩ :=
    exists_isCompletelyRationalVacuumNet_majorana hc hj
  refine ⟨A, X, hA, hΩ, hW, hX, ht, hvac, hdiff, fun u ↦ ?_⟩
  obtain ⟨D', P, hP, hD, h, -⟩ := uniformInverse_completelyRational u
  exact ⟨D', P, hP, hD, h A X hX ht⟩

end CategoryTheory.Center
