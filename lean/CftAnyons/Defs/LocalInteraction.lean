/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ConjugationExponential
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Local interactions

A local interaction on a metric space `X` is what a finite spin system with sites in `X` gives: for
every set `S` of points the algebra of the sites in `S`, and finitely many self-adjoint terms, each
in the algebra of its support. No tensor product structure is assumed, so constrained spaces such as
those of anyon chains are allowed. The sites do not appear: `alg S` is the algebra of the sites that
lie in `S`.

## Main definitions

* `CftAnyons.LocalInteraction`: the algebras and the terms.
* `CftAnyons.LocalInteraction.hamiltonian`: the sum of the terms supported in a set.
* `CftAnyons.LocalInteraction.evolution`: the time evolution with these terms.
* `CftAnyons.LocalInteraction.IsBoundedBy`: range, strength and overlap number of one interaction.
* `CftAnyons.LocalInteraction.IsUniformlyLocal`: the bounds along a family whose mesh tends to zero.
-/

@[expose] public section

open Filter NormedSpace
open scoped Topology

namespace CftAnyons

/-- A local interaction with terms labelled by `T`: a net of unital star algebras on a Hilbert space
`K`, indexed by all subsets of `X`, isotone and commuting on disjoint sets, and for each label a
self-adjoint operator in the algebra of its support. `db: local-interaction` -/
structure LocalInteraction (X K T : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] where
  /-- The algebra of the sites in a set of points. -/
  alg : Set X →o StarSubalgebra ℂ (K →L[ℂ] K)
  /-- The algebras of disjoint sets commute. -/
  commute : ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ alg S, ∀ b ∈ alg S', Commute a b
  /-- The support of a term. -/
  supp : T → Set X
  /-- The terms of the interaction. -/
  term : T → K →L[ℂ] K
  /-- A term lies in the algebra of its support. -/
  term_mem : ∀ z, term z ∈ alg (supp z)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint_term : ∀ z, IsSelfAdjoint (term z)

namespace LocalInteraction

variable {X K T : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype T]

open scoped Classical in
/-- The sum of the terms whose support is contained in `U`. For `U = Set.univ` it is the sum of all
terms. `db: interaction-hamiltonian` -/
noncomputable def hamiltonian (Φ : LocalInteraction X K T) (U : Set X) : K →L[ℂ] K :=
  ∑ z with Φ.supp z ⊆ U, Φ.term z

/-- The evolution `exp (i t H) A exp (-i t H)` for the sum `H` of the terms supported in `U`.
`db: interaction-evolution` -/
noncomputable def evolution (Φ : LocalInteraction X K T) (U : Set X) (t : ℝ) (A : K →L[ℂ] K) :
    K →L[ℂ] K :=
  exp (((t : ℂ) * Complex.I) • Φ.hamiltonian U) * A *
    exp ((((-t : ℝ) : ℂ) * Complex.I) • Φ.hamiltonian U)

/-- The sum of all terms is the Hamiltonian of the whole space. `db: interaction-hamiltonian` -/
theorem hamiltonian_univ (Φ : LocalInteraction X K T) :
    Φ.hamiltonian Set.univ = ∑ z, Φ.term z := by
  classical
  simp [hamiltonian]

/-- The sum of the terms supported in `U` is self-adjoint. `db: interaction-hamiltonian` -/
theorem isSelfAdjoint_hamiltonian (Φ : LocalInteraction X K T) (U : Set X) :
    IsSelfAdjoint (Φ.hamiltonian U) :=
  isSelfAdjoint_sum _ fun z _ ↦ Φ.isSelfAdjoint_term z

/-- The sum of the terms supported in `U` lies in the algebra of `U`.
`db: interaction-hamiltonian` -/
theorem hamiltonian_mem (Φ : LocalInteraction X K T) (U : Set X) : Φ.hamiltonian U ∈ Φ.alg U := by
  classical
  exact sum_mem fun z hz ↦ Φ.alg.monotone (Finset.mem_filter.1 hz).2 (Φ.term_mem z)

/-- The evolution at time zero is the identity. `db: interaction-evolution` -/
@[simp]
theorem evolution_zero (Φ : LocalInteraction X K T) (U : Set X) (A : K →L[ℂ] K) :
    Φ.evolution U 0 A = A := by
  simp [evolution]

/-- The evolution preserves the norm. `db: interaction-evolution` -/
theorem norm_evolution (Φ : LocalInteraction X K T) (U : Set X) (t : ℝ) (A : K →L[ℂ] K) :
    ‖Φ.evolution U t A‖ = ‖A‖ :=
  norm_conj_exp (Φ.isSelfAdjoint_hamiltonian U) A t

/-- On a finite-dimensional space the evolution with the terms supported in `U` maps the algebra of
`U` into itself. `db: interaction-evolution` -/
theorem evolution_mem [FiniteDimensional ℂ K] (Φ : LocalInteraction X K T) (U : Set X) (t : ℝ)
    {A : K →L[ℂ] K} (hA : A ∈ Φ.alg U) : Φ.evolution U t A ∈ Φ.alg U := by
  let _ : Algebra ℚ (K →L[ℂ] K) := .compHom _ (algebraMap ℚ ℂ)
  have hc : IsClosed (Φ.alg U : Set (K →L[ℂ] K)) :=
    (Subalgebra.toSubmodule (Φ.alg U).toSubalgebra).isClosed_of_finiteDimensional
  have he (z : ℂ) : exp (z • Φ.hamiltonian U) ∈ Φ.alg U :=
    exp_mem hc ((Φ.alg U).smul_mem (Φ.hamiltonian_mem U) z)
  exact mul_mem (mul_mem (he _) hA) (he _)

/-- Every support has diameter at most `R`, every term has norm at most `b`, and every support meets
at most `g` supports, counted with multiplicity and with itself. `db: interaction-bounds` -/
structure IsBoundedBy [PseudoMetricSpace X] (Φ : LocalInteraction X K T) (R b : ℝ) (g : ℕ) :
    Prop where
  /-- The range. -/
  dist_le : ∀ z, ∀ x ∈ Φ.supp z, ∀ y ∈ Φ.supp z, dist x y ≤ R
  /-- The strength. -/
  norm_term_le : ∀ z, ‖Φ.term z‖ ≤ b
  /-- The number of overlaps. -/
  encard_le : ∀ z, {y | (Φ.supp y ∩ Φ.supp z).Nonempty}.encard ≤ g

/-- A family of interactions with mesh `a i → 0` along `l`: range `r * a i`, strength `J / a i`, at
most `g` overlaps, and a sum of the norms of the terms that grows less than exponentially in
`1 / a i`. `db: uniformly-local-family` -/
structure IsUniformlyLocal [PseudoMetricSpace X] {ι : Type*} {K T : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    [∀ i, Fintype (T i)] (Φ : ∀ i, LocalInteraction X (K i) (T i)) (l : Filter ι) (a : ι → ℝ)
    (r J : ℝ) (g : ℕ) : Prop where
  /-- The mesh is positive. -/
  mesh_pos : ∀ i, 0 < a i
  /-- The mesh tends to zero. -/
  tendsto_mesh : Tendsto a l (𝓝 0)
  /-- The range constant is positive. -/
  range_pos : 0 < r
  /-- The strength constant is positive. -/
  strength_pos : 0 < J
  /-- The bounds at every stage. -/
  isBoundedBy : ∀ i, (Φ i).IsBoundedBy (r * a i) (J / a i) g
  /-- The total strength grows less than exponentially in the inverse mesh. -/
  tendsto_log : Tendsto (fun i ↦ a i * Real.log (1 + ∑ z, ‖(Φ i).term z‖)) l (𝓝 0)

end LocalInteraction

end CftAnyons
