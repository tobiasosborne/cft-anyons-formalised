/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LogResolvent

/-! # Domains of powers of one plus a strip generator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The range of the `s`-th power of the log-resolvent. If the real functional calculus gives
the junk log-resolvent `0`, this is the bottom submodule for positive `s` and the top submodule
for `s = 0`. `db: power-domain` -/
noncomputable def powerDomain (X : H →L[ℂ] H) (s : ℕ) : Submodule ℂ H :=
  LinearMap.range (logResolvent X ^ s).toLinearMap

/-- Membership in a power domain is witnessed by a preimage under the log-resolvent power.
`db: power-domain` -/
theorem mem_powerDomain {X : H →L[ℂ] H} {s : ℕ} {x : H} :
    x ∈ powerDomain X s ↔ ∃ v, (logResolvent X ^ s) v = x := Iff.rfl

/-- The zeroth power has full domain. `db: power-domain` -/
@[simp] theorem powerDomain_zero (X : H →L[ℂ] H) : powerDomain X 0 = ⊤ := by
  rw [powerDomain, pow_zero]
  exact LinearMap.range_id

/-- The next power domain is the image of the previous one under the log-resolvent.
`db: power-domain` -/
theorem powerDomain_succ (X : H →L[ℂ] H) (s : ℕ) :
    powerDomain X (s + 1) = (powerDomain X s).map (logResolvent X).toLinearMap := by
  rw [powerDomain, pow_succ', powerDomain, ← LinearMap.range_comp]
  rfl

/-- The power domains decrease as the exponent increases. `db: power-domain` -/
theorem powerDomain_antitone (X : H →L[ℂ] H) : Antitone (powerDomain X) := by
  apply antitone_nat_of_succ_le
  intro s
  rw [powerDomain, pow_succ, powerDomain]
  exact LinearMap.range_comp_le_range _ _

end CftAnyons
