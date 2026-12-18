/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeMode
public import CftAnyons.Defs.StageComparison
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Local mode systems

A local mode system combines a stage embedding and dense-domain lifts with finite-range
lattice densities and their limiting modes. It defines smeared brackets on the stages and
coarse locality for operators on the limit space.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

variable {ι : Type*}

/-- A system of lattice densities with finite commutator range whose modes converge on lifts of
a common dense domain. `db: local-mode-system` -/
structure LocalModeSystem (l : Filter ι) (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] (𝓗 : Type*)
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] where
  /-- The stage embedding. -/
  S : StageEmbedding l H 𝓗
  /-- Lifts of the common dense domain. -/
  lifts : S.Lifts
  /-- The number of sites at each stage. -/
  N : ι → ℕ
  /-- The number of sites is positive at each stage. -/
  [neZero_N : ∀ i, NeZero (N i)]
  /-- The number of sites tends to infinity. -/
  tendsto_N : Tendsto N l atTop
  /-- The common upper bound on the commutator ranges. -/
  R : ℕ
  /-- The constant controlling the growth of the densities. -/
  C : ℝ
  /-- The growth constant is positive. -/
  C_pos : 0 < C
  /-- The local density at each stage and chirality. -/
  density : ∀ i, ℤˣ → ZMod (N i) → (H i →L[ℂ] H i)
  /-- Each local density is self-adjoint. -/
  isSelfAdjoint_density : ∀ i s j, IsSelfAdjoint (density i s j)
  /-- The density norms grow at most linearly in the number of sites. -/
  norm_density_le : ∀ i s j, ‖density i s j‖ ≤ C * N i
  /-- Eventually the diameter of the range window is smaller than the ring size. -/
  eventually_two_mul_lt : ∀ᶠ i in l, 2 * R < N i
  /-- Eventually every pair of chiralities has commutator range at most `R`. -/
  eventually_commRange : ∀ᶠ i in l, ∀ s s', CommRange R (density i s) (density i s')
  /-- The real constant added to the lattice zero mode. -/
  a : ι → ℤˣ → ℝ
  /-- The limiting modes act on the common dense domain. -/
  L : ℤˣ → ℤ → Module.End ℂ lifts.dom
  /-- For every chirality and mode the embedded lattice mode converges on each lifted vector. -/
  tendsto_mode : ∀ s m (ξ : lifts.dom),
    Tendsto (fun i ↦ S.J i (latticeMode (density i s) (s : ℤ) (a i s) m (lifts.lift i ξ)))
      l (𝓝 (L s m ξ : 𝓗))

attribute [instance] LocalModeSystem.neZero_N

-- Use constant one-dimensional stages and the full domain. Every density and mode vanishes.
noncomputable example : LocalModeSystem atTop (fun _ : ℕ ↦ ℂ) ℂ where
  S := {
    Λ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    norm_le_one := fun _ ↦ ContinuousLinearMap.norm_id_le
    tendsto_norm := fun _ ↦ tendsto_const_nhds
    J := fun _ ↦ LinearIsometry.id
    inner_Λ_left := fun _ _ _ ↦ rfl }
  lifts := {
    dom := ⊤
    dense_dom := by simp
    lift := fun _ ↦ Submodule.subtype ⊤
    tendsto_norm_sub := fun _ ↦ by simp }
  N i := i + 1
  neZero_N i := ⟨Nat.succ_ne_zero i⟩
  tendsto_N := tendsto_atTop_mono (fun i ↦ Nat.le_succ i) tendsto_id
  R := 0
  C := 1
  C_pos := zero_lt_one
  density := fun _ _ _ ↦ 0
  isSelfAdjoint_density := by simp
  norm_density_le := by
    intro i _ _
    rw [norm_zero, one_mul]
    positivity
  eventually_two_mul_lt := Eventually.of_forall fun i ↦ by simp
  eventually_commRange := Eventually.of_forall fun _ _ _ ↦ by simp [CommRange, Ring.lie_def]
  a := fun _ _ ↦ 0
  L := fun _ _ ↦ 0
  tendsto_mode := fun _ _ _ ↦ by simp [latticeMode]

namespace LocalModeSystem

variable {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

/-- The common dense domain of the limiting modes. `db: local-mode-domain` -/
abbrev dom : Submodule ℂ 𝓗 := M.lifts.dom

/-- The lattice mode at the specified stage, chirality and mode index. `db: stage-mode` -/
noncomputable abbrev mode (i : ι) (s : ℤˣ) (m : ℤ) : H i →L[ℂ] H i :=
  latticeMode (M.density i s) (s : ℤ) (M.a i s) m

/-- The cubic-phase density bracket smeared by a continuous function on the circle.
`db: smeared-bracket` -/
noncomputable def smearedBracket (i : ι) (s : ℤˣ) (g : C(UnitAddCircle, ℂ)) : H i →L[ℂ] H i :=
  ∑ j : ZMod (M.N i), ∑ k : ZMod (M.N i),
    (g (ZMod.toAddCircle k) * (ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (j - k)) - 1) ^ 3) •
      ⁅M.density i s j, M.density i s k⁆

/-- A coarsely local operator has uniformly bounded stage approximants converging strongly with
their adjoints. Eventually each approximant commutes with the densities at sites whose range
windows miss a fixed proper closed subset of the circle. `db: coarsely-local` -/
def CoarselyLocal (A : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∃ I : Set UnitAddCircle, IsClosed I ∧ I ≠ Set.univ ∧
    ∃ B : ∀ i, H i →L[ℂ] H i, BddAbove (Set.range fun i ↦ ‖B i‖) ∧
      (∀ ξ, Tendsto (fun i ↦ M.S.J i (B i (M.S.Λ i ξ))) l (𝓝 (A ξ))) ∧
      (∀ ξ, Tendsto (fun i ↦ M.S.J i (star (B i) (M.S.Λ i ξ))) l (𝓝 (star A ξ))) ∧
      ∀ᶠ i in l, ∀ (s : ℤˣ) (j : ZMod (M.N i)),
        (∀ k : ZMod (M.N i), (j - k).valMinAbs.natAbs ≤ M.R → ZMod.toAddCircle k ∉ I) →
          Commute (B i) (M.density i s j)

end LocalModeSystem

end CftAnyons
