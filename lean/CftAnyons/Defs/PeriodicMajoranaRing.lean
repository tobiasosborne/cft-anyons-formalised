/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.RamondVector

/-!
# The Majorana ring without a seam

The ring of `MajoranaRing` with `γ (x + n) = γ x` in place of `γ (x + n) = -γ x`, `n = 4 r`. Its
momenta in `[0, π]` are `2 π m / n`. The two real modes of the momenta `0` and `π` have no energy.
Together they are one complex mode, the mode `(0, 0)`. So the space of the modes and its embedding
in the space of two branches are those of the ring with the seam.
-/

@[expose] public section

namespace CftAnyons

/-- The one-particle vector of the site `x` of the ring with `4 r` sites and no seam. The mode
`(0, m)` has the momentum `2 π m / (4 r)`, and the mode `(1, m)` the momentum
`π - 2 π (m + 1) / (4 r)`. The mode `(0, 0)` holds the momentum `0` as its real part and the
momentum `π` as minus its imaginary part. `db: majorana-periodic-site` -/
noncomputable def majoranaPeriodicSite (r x : ℕ) : MajoranaRingModes r :=
  WithLp.toLp 2 fun p ↦
    if p.1 = 0 then
      if (p.2 : ℕ) = 0 then (√(1 / (4 * r)) : ℂ) * (1 - (-1) ^ x * Complex.I)
      else (√(2 / (4 * r)) : ℂ) * Complex.exp (-(2 * Real.pi * p.2 * x / (4 * r)) * Complex.I)
    else (√(2 / (4 * r)) : ℂ) *
      ((-1) ^ x * Complex.exp (2 * Real.pi * (p.2 + 1) * x / (4 * r) * Complex.I))

/-- `q` is the vector of the two periodic functions that agree on `(a, a + 1)` with the two
antiperiodic functions of the vector `p` of two branches. The mean values of the two functions are
the real part and minus the imaginary part of the entry `(0, 0)` of `q`.
`db: two-branch-periodic-cut` -/
def IsTwoBranchPeriodicCut (a : ℝ) (p q : TwoBranchL2) : Prop :=
  ∃ y z : lp (fun _ : ℕ ↦ ℂ) 2, IsRamondCut a (star p.fst) y ∧ IsRamondCut a p.snd z ∧
    q.fst 0 = y 0 - Complex.I * z 0 ∧ (∀ m : ℕ, 1 ≤ m → q.fst m = starRingEnd ℂ (y m)) ∧
    ∀ m : ℕ, q.snd m = z (m + 1)

end CftAnyons
