/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNetOfSetFamily
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LimitNet
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.Results.Limits.LatticeLimitNet
import CftAnyons.Results.Nets.MajoranaRingLimitNet
import CftAnyons.Results.Nets.TwoBranchNet
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The limit net of a Majorana ring as a net on the circle

The ring is that of `4 r` Majorana operators with the seam `γ (x + 4 r) = -γ x`, restricted to the
even part of its Fock space. That is one half of the critical Ising ring, the sector where the
product of the spin flips is one. The limit algebras of the lattice algebras, read on the arcs of
the circle, and the vacuum vector form a `CircleNet`. It is the net of the even part of two Majorana
branches, so it is Haag dual and inner continuous and its vacuum is cyclic and separating.

The last section is an example for `exists_lattice_limit_net`: one spin at one point satisfies all
its hypotheses.
-/

public section

open Filter
open scoped InnerProductSpace

namespace CftAnyons

section ring

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
  {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
  [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
  [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
  {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
  {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}

/-- **The limit net of the even part of a Majorana ring is the net of the even part of two Majorana
branches.** The ring has `4 r` Majorana operators with a seam, restricted to the even part of its
Fock space: one half of the critical Ising ring. The limit algebras of its lattice algebras are
isotone and local, and with the vacuum vector `ω` they form a net on the circle. This net equals
every net `B` with `B.algebras I = evenAlgebra c j (twoBranchSpace I)` and the vacuum `Ω`, such as
the one of `exists_criticalIsingRing_limit`; such a `B` exists by `exists_twoBranchNet`. The heats of
`P` are arbitrary and only its isometries enter, so this does not tie the net to the Hamiltonian of
the ring and does not say that `ω` has energy zero. That is in `exists_criticalIsingRing_limit`.
`module: limit-circle-net.eq` -/
theorem ofSetFamily_limitNet_majoranaRing_eq
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (P : HeatLimit atTop (fun k ↦ K (k + 1)) H H) (hP : P.emb = fun k ↦ V (k + 1))
    (hP' : P.limitEmb = LinearIsometry.id)
    {𝓐 : ∀ k, Set (AddCircle (1 : ℝ)) → StarSubalgebra ℂ (K (k + 1) →L[ℂ] K (k + 1))}
    (h𝓐 : ∀ k S, 𝓐 k S = (evenAlgebra (c' (k + 1)) (j' (k + 1)) {f | ∃ x < 4 * (k + 1),
        ((x / (4 * ((k + 1 : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧
          f = majoranaSite (k + 1) x}).toStarSubalgebra)
    {ω : H} (hω : j ω = Ω) :
    ∃ (hmono : Monotone (P.limitNet 𝓐))
      (hlocal : ∀ S S', Disjoint S S' → ∀ a ∈ P.limitNet 𝓐 S, ∀ b ∈ P.limitNet 𝓐 S', Commute a b)
      (hnorm : ‖ω‖ = 1),
      ∀ B : CircleNet H, (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) →
        j B.vacuum = Ω →
          CircleNet.ofSetFamily (P.limitNet 𝓐) hmono hlocal circleTurnPoint_periodic.lift ω hnorm =
            B := by
  have hcomm (k) (S S' : Set (AddCircle (1 : ℝ))) (h : Disjoint S S') :
      ∀ a ∈ 𝓐 k S, ∀ b ∈ 𝓐 k S', Commute a b := by
    obtain ⟨Φ, hΦ, -⟩ := exists_majoranaRingInteraction k.succ_pos (hc' (k + 1)) (hj' (k + 1))
    rw [h𝓐, h𝓐, ← hΦ, ← hΦ]
    exact Φ.commute S S' h
  refine ⟨P.limitNet_mono 𝓐, fun S S' h a ha b hb ↦ P.commute_of_mem_limitNet 𝓐 hcomm h ha hb,
    by rw [← j.norm_map, hω, hc.norm_vacuum], fun B hB hBΩ ↦ ?_⟩
  obtain ⟨A, hA, v, hv⟩ := B
  obtain rfl : v = ω := j.injective (hBΩ.trans hω.symm)
  simp only [CircleNet.ofSetFamily, CircleNet.mk.injEq, and_true]
  ext1
  funext I
  exact (limitNet_majoranaRing_eq hc hj hc' hj' U hU hUc V hV P hP hP' h𝓐 I).trans (hB I).symm

/-- The limit net of the even part of a Majorana ring, one half of the critical Ising ring, is a net
on the circle that is Haag dual and inner continuous and has a cyclic and separating vacuum. These
are the properties of the net of the even part of two Majorana branches. Nothing is said about
covariance, strong additivity or uniqueness of the vacuum. `module: limit-circle-net.properties` -/
theorem ofSetFamily_limitNet_majoranaRing_properties
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (P : HeatLimit atTop (fun k ↦ K (k + 1)) H H) (hP : P.emb = fun k ↦ V (k + 1))
    (hP' : P.limitEmb = LinearIsometry.id)
    {𝓐 : ∀ k, Set (AddCircle (1 : ℝ)) → StarSubalgebra ℂ (K (k + 1) →L[ℂ] K (k + 1))}
    (h𝓐 : ∀ k S, 𝓐 k S = (evenAlgebra (c' (k + 1)) (j' (k + 1)) {f | ∃ x < 4 * (k + 1),
        ((x / (4 * ((k + 1 : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧
          f = majoranaSite (k + 1) x}).toStarSubalgebra)
    {ω : H} (hω : j ω = Ω) :
    ∃ (hmono : Monotone (P.limitNet 𝓐))
      (hlocal : ∀ S S', Disjoint S S' → ∀ a ∈ P.limitNet 𝓐 S, ∀ b ∈ P.limitNet 𝓐 S', Commute a b)
      (hnorm : ‖ω‖ = 1),
      let A := CircleNet.ofSetFamily (P.limitNet 𝓐) hmono hlocal circleTurnPoint_periodic.lift ω
        hnorm
      A.IsHaagDual ∧ A.HasCyclicSeparatingVacuum ∧ A.IsInnerContinuous := by
  obtain ⟨hmono, hlocal, hnorm, h⟩ :=
    ofSetFamily_limitNet_majoranaRing_eq hc hj hc' hj' U hU hUc V hV P hP hP' h𝓐 hω
  obtain ⟨B, hB, hBΩ, hD, hcs, hin, -⟩ := exists_twoBranchNet hc hj
  refine ⟨hmono, hlocal, hnorm, ?_⟩
  rw [h B hB hBΩ]
  exact ⟨hD, hcs, hin⟩

end ring

/-! ### Example: one spin at one point -/

section oneSpin

open scoped Classical in
/-- One system `K` at the point `x₀` of `X` with one self-adjoint term `h`. The algebra of a set is
all of `B(K)` if the set contains `x₀`, and the scalars otherwise. -/
private noncomputable def oneSpin {X K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (x₀ : X) (h : K →L[ℂ] K) (hh : IsSelfAdjoint h) :
    LocalInteraction X K Unit where
  alg :=
    { toFun := fun S ↦ if x₀ ∈ S then ⊤ else ⊥
      monotone' := fun S S' hS ↦ by
        by_cases h1 : x₀ ∈ S
        · simp only [h1, hS h1, ite_true, le_refl]
        · simp only [h1, ite_false, bot_le] }
  commute S S' hd a ha b hb := by
    by_cases h1 : x₀ ∈ S
    · change b ∈ (if x₀ ∈ S' then ⊤ else ⊥ : StarSubalgebra ℂ (K →L[ℂ] K)) at hb
      rw [ite_eq_right (Set.disjoint_left.1 hd h1), StarSubalgebra.mem_bot] at hb
      obtain ⟨z, rfl⟩ := hb
      exact (Algebra.commutes z a).symm
    · change a ∈ (if x₀ ∈ S then ⊤ else ⊥ : StarSubalgebra ℂ (K →L[ℂ] K)) at ha
      rw [ite_eq_right h1, StarSubalgebra.mem_bot] at ha
      obtain ⟨z, rfl⟩ := ha
      exact Algebra.commutes z b
  supp _ := {x₀}
  term _ := h
  term_mem _ := by
    change h ∈ (if x₀ ∈ ({x₀} : Set X) then ⊤ else ⊥ : StarSubalgebra ℂ (K →L[ℂ] K))
    rw [ite_eq_left (Set.mem_singleton x₀)]
    trivial
  isSelfAdjoint_term _ := hh

variable {X K : Type*} [MetricSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

omit [MetricSpace X] in
private theorem oneSpin_hamiltonian (x₀ : X) {h : K →L[ℂ] K} (hh : IsSelfAdjoint h) :
    (oneSpin x₀ h hh).hamiltonian Set.univ = h := by
  rw [LocalInteraction.hamiltonian_univ]
  simp [oneSpin]

/-- The constant sequence of one spin at one point is uniformly local with the mesh `1 / (n + 1)`
and all constants equal to one. -/
private theorem oneSpin_isUniformlyLocal (x₀ : X) {h : K →L[ℂ] K} (hh : IsSelfAdjoint h)
    (hn : ‖h‖ ≤ 1) :
    LocalInteraction.IsUniformlyLocal (fun _ : ℕ ↦ oneSpin x₀ h hh) atTop
      (fun n ↦ 1 / ((n : ℝ) + 1)) 1 1 1 where
  mesh_pos _ := by positivity
  tendsto_mesh := tendsto_one_div_add_atTop_nhds_zero_nat
  range_pos := one_pos
  strength_pos := one_pos
  isBoundedBy n :=
    { dist_le := by
        rintro - x rfl y rfl
        rw [dist_self]
        positivity
      norm_term_le := fun _ ↦ by
        refine hn.trans ?_
        rw [one_div_one_div]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      encard_le := fun z ↦ (Set.encard_le_encard (Set.subset_univ _)).trans (by simp) }
  tendsto_log := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
      (Real.log (1 + ∑ z : Unit, ‖(oneSpin x₀ h hh).term z‖))

/-- **The limit of a lattice model may be concentrated at one point.** Take one spin at the point
`x₀` of a compact metric space, at every stage the same, with one fixed term `h ≥ 0`, `‖h‖ ≤ 1`,
that has a kernel. All hypotheses of `exists_lattice_limit_net` hold, with the ground state energy
zero, for every `β > 0`. The algebra of a set without `x₀` consists of the scalars at every stage,
so on paper the same holds for its limit algebra. -/
example [CompactSpace X] [FiniteDimensional ℂ K] (x₀ : X) {h : K →L[ℂ] K} (h0 : 0 ≤ h)
    (hn : ‖h‖ ≤ 1) {ξ : K} (hξ : ξ ≠ 0) (hhξ : h ξ = 0) {β : ℝ} (hβ : 0 < β) :=
  exists_lattice_limit_net (fun _ ↦ oneSpin x₀ h (.of_nonneg h0))
    (oneSpin_isUniformlyLocal x₀ (.of_nonneg h0) hn) (fun _ ↦ 0)
    (fun _ ↦ by simpa [oneSpin_hamiltonian] using h0)
    (fun _ ↦ ⟨ξ, hξ, by simp [oneSpin_hamiltonian, hhξ]⟩) hβ (fun _ ↦ le_rfl)

end oneSpin

end CftAnyons
