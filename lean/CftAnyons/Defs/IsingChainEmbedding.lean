/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.IsingChain
public import CftAnyons.Defs.PeriodicMajoranaRing
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The comparison of the spin chain with two Majorana branches

The space of the critical Ising chain with `2 r` spins is compared with two copies of the even part
of the Fock space of two Majorana branches, one for each value of the spin flip symmetry.
-/

@[expose] public section

namespace CftAnyons

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `V` compares the chain with `2 r` spins with two copies of the even part `j` of a representation
`c` of the one-particle space of two branches. The first copy belongs to the value `1` of the spin
flip symmetry and to the ring with the seam, the second to the value `-1` and to the ring without a
seam. The last two fields fix the vector over the vacuum `Ω`: without them `V` is not determined up
to phases. `db: ising-chain-embedding` -/
structure IsIsingChainEmbedding (c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F)
    (r : ℕ) [NeZero (2 * r)] (V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)) : Prop where
  /-- The spin flip symmetry is the sign of the summand. -/
  symmetry : ∀ ξ, V (spinString (2 * r) (2 * r) ξ) = WithLp.toLp 2 ((V ξ).fst, -(V ξ).snd)
  /-- In the first summand two Jordan–Wigner operators become two fields of the ring with the
  seam. -/
  pair_fst : ∀ x < 4 * r, ∀ y < 4 * r, ∀ ξ,
    j (V (chainMajorana (2 * r) x (chainMajorana (2 * r) y ξ))).fst =
      c (majoranaRingEmbedding r (majoranaSite r x))
        (c (majoranaRingEmbedding r (majoranaSite r y)) (j (V ξ).fst))
  /-- In the second summand they become two fields of the ring without a seam. -/
  pair_snd : ∀ x < 4 * r, ∀ y < 4 * r, ∀ ξ,
    j (V (chainMajorana (2 * r) x (chainMajorana (2 * r) y ξ))).snd =
      c (majoranaRingEmbedding r (majoranaPeriodicSite r x))
        (c (majoranaRingEmbedding r (majoranaPeriodicSite r y)) (j (V ξ).snd))
  /-- The vacuum of the first summand comes from the chain. -/
  vacuum_fst : ∃ ξ, j (V ξ).fst = Ω ∧ (V ξ).snd = 0
  /-- The vacuum of the second summand comes from the chain. -/
  vacuum_snd : ∃ ξ, (V ξ).fst = 0 ∧ j (V ξ).snd = Ω

end CftAnyons
